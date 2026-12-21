package impl; // 和其他优化类放在同一个包，方便共享类和方法

import java.util.*; // 引入存指令、查名字和去重用的集合
import java.util.regex.*; // 用正则从 IR 文本中提取操作数和标签
import static impl.IR.*; // 直接使用 IR 里的类型、指令匹配规则和图操作


final class CycleReduction { // 找到完整的重复周期，把这段的贡献合并计算，再处理零头
    private final Optimizer ir; // 保存共享的优化器，生成临时名和调用其他优化时用它
    private static final Pattern VARIABLE=Pattern.compile("%[A-Za-z_.$][A-Za-z0-9_.$]*"); // 定义正则，后面用来识别变量名
    private int period=1, upper=Integer.MAX_VALUE; // 公共周期先取 1，下标上界先按 i32 最大值算
    private String variable; // 记下正在跟踪的循环变量
    private record Progression(long first,long step,String addend) {} // 记录数列起点、步长与可选的外部加数
    private final Set<Progression> guards=new LinkedHashSet<>(); // 用集合记录需要的保护条件
    private static final Pattern PICK=Pattern.compile("select i1 (%\\w+), i32 (\\S+), i32 (\\S+)"); // 定义正则，后面用来识别条件选择

    CycleReduction(Optimizer ir) { this.ir=ir; } // 连接当前优化器和它的指令生成工具

    private static long gcd(long a,long b) { // 用辗转相除法求最大公因数
        while (b!=0) { long t=a%b; a=b; b=t; } // 只要 b 不为零就继续下一步
        return a; // 返回 a，供调用者继续使用
    } // gcd 处理完毕

    private boolean within(Progression p,int first) { // 检查等差变化的数值界并登记必要条件
        if (p.first<Integer.MIN_VALUE || p.first>Integer.MAX_VALUE // 检查结果是否会超出整数范围
                || Math.abs(p.step)>Integer.MAX_VALUE || p.step==0) return false; // 返回假，表示这个条件不成立
        if (p.addend!=null) { // 这里处理 p.addend 已经有值的情况
            guards.add(p); // 把 p 加入 guards
            return guards.size()<=2; // 判断需要的保护条件的数量不超过 2
        } // 上面的情况会直接返回，其余情况继续往下判断
        long room=p.step>0?Integer.MAX_VALUE-p.first:p.first-Integer.MIN_VALUE; // 根据条件在整数上限-p.first 和 p.first-整数下限中选一个
        upper=(int)Math.min(upper,first+1L+room/Math.abs(p.step)); // 取较小值，确定上界
        return true; // 返回真，表示这个条件成立
    } // within 处理完毕

    private boolean include(long d,Progression p,int first) { // 由步长和模数求周期，再合入公共周期
        if (d<=1) return false; // 如果 d 不超过 1，就返回假
        if (p.addend==null && (p.step>0?p.first<0:p.first>0)) return false; // 检查步长和循环方向，满足条件时返回假
        long unit=d/gcd(Math.abs(p.step),d); // 每次走 step，要走这么多步余数才会回到原值
        long lcm=(period/gcd(period,unit))*unit; // 取新旧周期的最小公倍数，让两种重复规律同时对齐
        if (first+2*lcm>upper) return false; // 如果 first+2*lcm 大于 upper，就返回假
        period=(int)lcm; // 把 lcm 作为周期
        return true; // 返回真，表示这个条件成立
    } // include 处理完毕

    private boolean includeVariable(String divisor,Progression p,Set<String> local) { // 检查能否接纳由循环外变量给出的除数
        if (!divisor.startsWith("%") || local.contains(divisor)) return false; // 如果 divisor 不是局部名字或 local 中有 divisor，就返回假
        if (p.addend==null && (p.step>0?p.first<0:p.first>0)) return false; // 检查步长和循环方向，满足条件时返回假
        if (variable!=null && !variable.equals(divisor)) return false; // 如果 variable 已经有值且 variable 与 divisor 不同，就返回假
        variable=divisor; // 把 divisor 作为当前的 variable
        return true; // 返回真，表示这个条件成立
    } // includeVariable 处理完毕

    private boolean periodic(Loop loop,int first,PeriodicMap map) { // 例如 i%3 的贡献每三步重复，但累加和仍在增长，不能把总和也当成重复值
        Map<String,Progression> offsets=new HashMap<>(); // 建表记录相对起点的偏移
        Map<String,String> sums=new HashMap<>(); // 建表记录累加项
        Set<String> local=new HashSet<>(loop.initial().keySet()); // 拷贝当前内容，准备单独处理 local
        local.add(loop.condition()); // 把 loop 的循环条件加入 local
        offsets.put(loop.index(),new Progression(first,1,null)); // 记下相对起点的偏移，按循环下标查找
        for (String k:loop.initial().keySet()) if (!k.equals(loop.index())) sums.put(k,k); // 逐个检查循环头里需要从上一轮传过来的值
        for (String line:loop.instructions()) { // 按原顺序检查循环体里的每条计算指令
            int at=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            if (at<0 || line.contains("undef") || line.contains("poison")) return false; // 如果这行没有定义新值或 line 中有 “undef”或 line 中有 “poison”，就返回假
            String dst=line.substring(0,at),rhs=line.substring(at+3); // 分出指令定义的名字和计算这个值的表达式
            local.add(dst); // 把 dst 加入 local
            if (map!=null && map.inputs.containsKey(dst)) { // 这里处理 map 已经有值且 map.inputs 中有 dst 的情况
                if (offsets.containsKey(map.inputs.get(dst))) return false; // 如果 offsets 中有 map.inputs[dst]，就返回假
                sums.put(dst,map.state); // 记下累加项，按 dst 查找
                continue; // 跳过本轮剩下的代码，继续下一轮
            } // 这个分支到这里结束
            Matcher op=BINARY.matcher(rhs); // 按整数二元运算的格式匹配，提取运算符和左右两项
            if (op.matches()) { // 匹配到整数二元运算时进入这个分支
                String a=op.group(2),b=op.group(3),kind=op.group(1); // 从匹配结果中分别取出左操作数、右操作数、运算符
                if ((kind.equals("add") || kind.equals("mul")) && (offsets.containsKey(b) || sums.containsKey(b))) { // 这里处理操作是 add 或操作是 mul 且 offsets 中有 b 或 sums 中有 b 的情况
                    String t=a; a=b; b=t; // 把 a 作为当前的 t
                } // 这个分支到这里结束
                if (offsets.containsKey(b) || sums.containsKey(b)) return false; // 如果 offsets 中有 b 或 sums 中有 b，就返回假
                if (offsets.containsKey(a)) { // 这里处理 offsets 中有 a 的情况
                    Integer k=constant(b); // 检查 b 能否直接读成整数常量
                    Progression p=offsets.get(a), q; // 查左操作数的起点和步长，准备推出结果的变化规律
                    if (k==null) { // 这里处理 k 还没确定的情况
                        if (kind.equals("srem")) { // 这里处理操作是 srem 的情况
                            if (!includeVariable(b,p,local)) return false; // 如果 includeVariable 的检查未通过，就返回假
                            continue; // 跳过本轮剩下的代码，继续下一轮
                        } // 这个分支到这里结束
                        if (!kind.equals("add") || !b.startsWith("%") || local.contains(b) || p.addend!=null) return false; // 如果操作不是 add 或 b 不是局部名字或 local 中有 b 或 p.addend 已经有值，就返回假
                        q=new Progression(p.first,p.step,b); // 记录数列起点、步长与可选的外部加数
                    } else if (kind.equals("srem")) { // 这里处理操作是 srem 的情况
                        if (!include(Math.abs(k.longValue()),p,first)) return false; // 如果 include 的检查未通过，就返回假
                        continue; // 跳过本轮剩下的代码，继续下一轮
                    } else if (kind.equals("add") || kind.equals("sub")) { // 这里处理操作是 add 或操作是 sub 的情况
                        q=new Progression(p.first+(kind.equals("add")?k.longValue():-k.longValue()),p.step,p.addend); // 记录数列起点、步长与可选的外部加数
                    } else if (kind.equals("mul") && p.addend==null) { // 这里处理操作是 mul 且 p.addend 还没确定的情况
                        q=new Progression(p.first*k,p.step*k,null); // 记录数列起点、步长与可选的外部加数
                    } else return false; // 返回假，表示这个条件不成立
                    if (!within(q,first)) return false; // 如果 within 的检查未通过，就返回假
                    offsets.put(dst,q); // 记下相对起点的偏移，按 dst 查找
                } else if (sums.containsKey(a)) { // 这里处理 sums 中有 a 的情况
                    if (!(kind.equals("add") || kind.equals("sub"))) return false; // 如果不满足“操作是 add 或操作是 sub”，就返回假
                    sums.put(dst,sums.get(a)); // 记下累加项，按 dst 查找
                } // 这个分支到这里结束
            } else { // 不是二元运算时，再看看是否按条件从两个累积结果中选一个
                Matcher choice=PICK.matcher(rhs); // 尝试匹配条件选择
                if (choice.matches() && sums.containsKey(choice.group(2))) { // 匹配到条件选择且 sums 中有 choice 匹配出的第 2 项时进入这个分支
                    String sum=sums.get(choice.group(2)); // 从累加项里取出下标 choice 匹配出的第 2 项处的内容
                    if (!sum.equals(sums.get(choice.group(3)))) return false; // 检查匹配到的操作数是否符合要求，满足条件时返回假
                    sums.put(dst,sum); // 记下累加项，按 dst 查找
                    continue; // 跳过本轮剩下的代码，继续下一轮
                } // 这个分支到这里结束
                if (!(rhs.startsWith("load ") || rhs.startsWith("getelementptr ") || // 检查指针及访问位置
                        rhs.startsWith("select ") || rhs.startsWith("icmp ") || rhs.startsWith("zext ") // 选择、比较和扩位也能保留，但还要继续检查它们依赖的值
                        || rhs.startsWith("and i32 ") || rhs.startsWith("and i1 ") || rhs.startsWith("or i1 ") || ir.scalarCalls.readOnly(rhs))) return false; // 返回假，表示这个条件不成立
                Matcher uses=VARIABLE.matcher(rhs); // 尝试匹配变量名
                while (uses.find()) if (sums.containsKey(uses.group()) || offsets.containsKey(uses.group())) return false; // 在这条指令里继续查找变量名
            } // 这一类指令的匹配处理完成
        } // 对 line 的处理结束，继续看下一项
        for (String k:loop.initial().keySet()) // 逐个检查循环头里需要从上一轮传过来的值
            if (!k.equals(loop.index()) && !k.equals(sums.get(loop.next().get(k)))) return false; // 检查表达式与循环下标的关系，满足条件时返回假
        return period>1 || variable!=null; // 判断 period 大于 1 或 variable 已经有值
    } // periodic 处理完毕

    boolean run(Map<String,BasicBlock> blocks,Loop l,BasicBlock tail) { // 从普通循环入口尝试周期归约
        return run(blocks,l,tail,null); // 接入已有向量路径，再尝试周期归约
    } // run 处理完毕

    boolean run(Map<String,BasicBlock> blocks,Loop l,BasicBlock tail,BasicBlock vector) { // 接入已有向量路径，再尝试周期归约
        return run(blocks,l,tail,vector,null); // 结合可选的周期映射构造探测、跳步和收尾
    } // run 处理完毕

    boolean run(Map<String,BasicBlock> blocks,Loop l,BasicBlock tail,BasicBlock vector,PeriodicMap map) { // 结合可选的周期映射构造探测、跳步和收尾
        Integer first=constant(l.start()),end=constant(l.limit()); // 分别尝试把这几个操作数解析成常量，不能确定时保留 null
        if (first==null || first<0 || l.initial().size()<2 || l.initial().size()>5 // 检查循环体长度和处理成本
                || l.instructions().size()>40 || !periodic(l,first,map)) return false; // 未满足 run 的要求，交回调用者处理
        long minimum=first+(vector==null?2L:32L)*period; // 已经能向量化时，要重复更多周期才值得切换算法
        if (variable!=null) minimum=first+Math.max(1024L,32L*period); // variable 已经有值时更新 minimum
        if (map!=null) minimum=first+Math.max(2048L,64L*period); // map 已经有值时更新 minimum
        if (minimum>upper) return false; // 如果 minimum 大于 upper，就放弃这次改写
        int threshold=(int)minimum; // 把 minimum 作为当前的 threshold
        if (end!=null && (end<threshold || end>upper)) return false; // 检查所需信息是否齐全，满足条件时放弃这次改写
        BasicBlock cycle=new BasicBlock("p6cycle"+ir.fresh().substring(6)); // 新建保存 cycle 路径指令的基本块
        BasicBlock done=new BasicBlock("p6scale"+ir.fresh().substring(6)); // 新建保存 done 路径指令的基本块
        List<String> pre=l.before().lines; // 取出前置块中待处理的指令列表
        String branch=pre.remove(pre.size()-1); // 移除 pre.size()-1，把取出的内容留给 branch
        String fallback=tail.name; // 取出 tail 的标签名
        if (vector!=null || map!=null) { // 这里处理 vector 已经有值或 map 已经有值的情况
            BasicBlock dispatch=new BasicBlock("p6dispatch"+ir.fresh().substring(6)); // 新建保存 dispatch 路径指令的基本块
            dispatch.lines.add(branch); // 向 dispatch 块追加 branch
            blocks.put(dispatch.name,dispatch); // 把 dispatch 按标签加入块表
            Matcher target=Pattern.compile("label %(\\w+)").matcher(branch); // 用这里的正则匹配 branch
            while (target.find()) { // 在这条指令里继续查找 target 的匹配项
                BasicBlock to=blocks.get(target.group(1)); // 按跳转目标找对应的基本块
                for (int j=0;j<to.lines.size() && to.lines.get(j).contains(" = phi ");j++) // 按下标逐行扫描当前块，注意末尾跳转和普通计算的分界
                    to.lines.set(j,to.lines.get(j).replace(", %"+l.before().name+" ]",", %"+dispatch.name+" ]")); // 更新这条指令中已改变的名字或跳转目标
            } // 重新检查循环条件，决定是否继续
            fallback=dispatch.name; // 取出 dispatch 的标签名
        } // 这个分支到这里结束
        String ok=ir.emit(pre,"icmp sge i32 "+l.limit()+", "+threshold); // 判断左边是否大于等于右边
        if (upper<Integer.MAX_VALUE) { // 这里处理 upper 小于整数上限的情况
            String safe=ir.emit(pre,"icmp sle i32 "+l.limit()+", "+upper); // 判断左边是否小于等于右边
            ok=ir.emit(pre,"and i1 "+ok+", "+safe); // 所有条件都成立才通过
        } // 这个分支到这里结束
        for (Progression p:guards) { // 从需要的保护条件中逐个取出 p
            String x=ir.emit(pre,"sext i32 "+p.addend+" to i64"); // 保留符号扩宽整数，给中间计算留出空间
            String a=ir.emit(pre,"add i64 "+x+", "+p.first); // 计算 x 加 p.first，结果记作 a
            String n=ir.emit(pre,"sext i32 "+l.limit()+" to i64"); // 保留符号扩宽整数，给中间计算留出空间
            String span=ir.emit(pre,"sub i64 "+n+", "+(first+1L)); // 用左边的值减去右边的值，结果记作 span
            String shift=ir.emit(pre,"mul i64 "+span+", "+p.step); // 计算 span 乘 p.step，结果记作 shift
            String b=ir.emit(pre,"add i64 "+a+", "+shift); // 让 a 加上 shift
            String signed=ir.emit(pre,"icmp "+(p.step>0?"sge":"sle")+" i64 "+a+", 0"); // 按原来的比较方式生成新的判断结果
            String fits=ir.emit(pre,"icmp "+(p.step>0?"sle i64 "+b+", 2147483647":"sge i64 "+b+", -2147483648")); // 按原来的比较方式生成新的判断结果
            ok=ir.emit(pre,"and i1 "+ok+", "+signed); // 所有条件都成立才通过
            ok=ir.emit(pre,"and i1 "+ok+", "+fits); // 所有条件都成立才通过
        } // 对 p 的处理结束，继续看下一项
        String width=Integer.toString(period), boundary=Integer.toString(first+period); // 把周期长度和判断能否走快速路径的边界写成 IR 常量
        if (variable!=null) { // 这里处理 variable 已经有值的情况
            String divisor=ir.emit(pre,"zext i32 "+variable+" to i64"); // 高位补零，把 variable 从 i32 转为 i64
            String extent=ir.emit(pre,"mul i64 "+divisor+", "+period); // 让 divisor 乘以 period
            String length=ir.emit(pre,"sub i32 "+l.limit()+", "+first); // 计算循环边界减 first，结果记作 length
            String cap=ir.emit(pre,"lshr i32 "+length+", "+(map==null?5:6)); // 逻辑右移，高位补零，结果记作 cap
            String maximum=ir.emit(pre,"zext i32 "+cap+" to i64"); // 高位补零，把 cap 从 i32 转为 i64
            String positive=ir.emit(pre,"icmp sgt i32 "+variable+", 1"); // 判断 variable 是否大于 1
            String small=ir.emit(pre,"icmp ule i64 "+extent+", "+maximum); // 按无符号数判断 extent 是否小于等于 maximum
            ok=ir.emit(pre,"and i1 "+ok+", "+positive); // 所有条件都成立才通过
            ok=ir.emit(pre,"and i1 "+ok+", "+small); // 所有条件都成立才通过
            width=ir.emit(pre,"trunc i64 "+extent+" to i32"); // 只保留低位，把 extent 从 i64 转为 i32
            boundary=ir.emit(pre,"add i32 "+width+", "+first); // 让 width 加上 first
        } // 这个分支到这里结束
        SignedCycle signed=map==null?null:SignedCycle.match(ir,l,map.state); // 从循环体识别适用的带符号更新，条件不符就留空
        if (map!=null && signed==null) ok=map.guard(l.before(),l.initial().get(map.state),ok); // 若 map 已经有值且 signed 还没确定时，检查初始值是否在允许的模数范围内
        pre.add("br i1 "+ok+", label %"+cycle.name+", label %"+fallback); // 按条件把控制流接到真、假两个目标
        Map<String,String> names=new LinkedHashMap<>(); // 建表记录原名和新值的对应关系
        names.put(l.condition(),"true"); // 登记替换关系，后面用真代替 l 的循环条件
        for (String key:l.initial().keySet()) names.put(key,ir.fresh()); // 逐个检查循环头里需要从上一轮传过来的值，为这份副本中的结果分配新名字，避免和原定义冲突
        for (String line:l.instructions()) { // 按原顺序检查循环体里的每条计算指令
            names.put(line.substring(0,line.indexOf(" = ")),ir.fresh()); // 为这份副本中的结果分配新名字，避免和原定义冲突
            cycle.lines.add(renameValues(line,names)); // 复制这条指令，同时换成当前路径的新名字
        } // 对 line 的处理结束，继续看下一项
        String next=names.get(l.next().get(l.index())); // 查出循环下标的回边值在替换表里对应的新值
        String more=ir.emit(cycle.lines,"icmp slt i32 "+next+", "+boundary); // 判断 next 是否小于 boundary
        String coefficient=null; // 先用 null 表示 coefficient 还没确定
        BasicBlock output=done; // 把 done 作为当前的 output
        if (map==null) cycle.lines.add("br i1 "+more+", label %"+cycle.name+", label %"+done.name); // 若 map 还没确定时，条件为真就去 cycle，否则去 done
        else if (signed!=null) { // 这里处理 signed 已经有值的情况
            BasicBlock verify=new BasicBlock("p6checksign"+ir.fresh().substring(6)); // 新建保存 verify 路径指令的基本块
            String valid=signed.observe(l.before(),cycle,verify,l.initial(),names); // 让探测块兼任循环头，收集周期变化
            cycle.lines.add("br i1 "+more+", label %"+cycle.name+", label %"+verify.name); // 条件为真就去 cycle，否则去 verify
            verify.lines.add("br i1 "+valid+", label %"+done.name+", label %"+fallback); // 按条件把控制流接到真、假两个目标
            blocks.put(verify.name,verify); // 把 verify 按标签加入块表
        } else { // 另一种情况要测出一个周期把旧值变成新值的公式
            coefficient=map.probe(blocks,l,cycle,done,fallback,names,more); // 生成探测代码，验证可用时转入周期计算
            output=new BasicBlock("p6iterate"+ir.fresh().substring(6)); // 新建保存 output 路径指令的基本块
            blocks.put(output.name,output); // 把 output 按标签加入块表
        } // 这个分支到这里结束
        String count=ir.emit(done.lines,"sub i32 "+l.limit()+", "+first); // 计算循环边界减 first，结果记作 count
        String times=ir.emit(done.lines,"sdiv i32 "+count+", "+width); // 求 count 除以 width 的整数商
        String skipped=null; // 先用 null 表示 skipped 还没确定
        if (signed!=null) { // 这里处理 signed 已经有值的情况
            times=ir.emit(done.lines,"sub i32 "+times+", 1"); // 用 times 减去 1
            String inner=ir.emit(done.lines,"sub i32 "+times+", 1"); // 用 times 减去 1
            skipped=ir.emit(done.lines,"zext i32 "+inner+" to i64"); // 高位补零，把 inner 从 i32 转为 i64
        } // 这个分支到这里结束
        int pos=0; // 把位置设为 0
        for (String key:l.initial().keySet()) { // 逐个检查循环头里需要从上一轮传过来的值
            String value=names.get(l.next().get(key)); // 查出 key 的回边值在替换表里对应的新值
            boolean index=key.equals(l.index()); // 记下 key 和循环下标是否相同
            String init=index?first.toString():signed==null?"0":l.initial().get(key); // 按“标记 index 为真”的判断结果选择初值的取值
            cycle.lines.add(pos,names.get(key)+" = phi i32 [ "+init+", %"+l.before().name+ // 把初次进入和回跳时的值合到一起
                    " ], [ "+value+", %"+cycle.name+" ]"); // 从回边回来时，把上次算出的结果当作本轮输入
            String result; // 给一次跨过多个周期后的结果留个位置
            if (signed!=null && !index) result=signed.skip(done,value,skipped); // 若 signed 已经有值且标记 index 为假，就根据周期变化和重复次数推进当前状态
            else if (map!=null && !index) // map 已经有值且标记 index 为假时，用已收集的变换计算更新后的状态
                result=map.apply(done,output,tail,times,l.initial().get(key),coefficient,value); // 用已收集的变换计算更新后的状态
            else { // 普通下标和累加量都能用每周期增量乘以周期数来更新
                String scaled=ir.emit(done.lines,"mul i32 "+times+", "+(index?width:value)); // 把两项相乘，结果记作 scaled
                result=ir.emit(done.lines,"add i32 "+l.initial().get(key)+", "+scaled); // 把两项加起来，结果记作 result
            } // 这个分支到这里结束
            tail.lines.set(pos,tail.lines.get(pos)+", [ "+result+", %"+output.name+" ]"); // 把改写后的内容放回收尾部分的指令的对应位置
            pos++; // 把位置加一
        } // 对 key 的处理结束，继续看下一项
        done.lines.add("br label %"+(output==done?tail.name:output.name)); // 把当前路径接到指定的目标块
        blocks.put(cycle.name,cycle); // 把 cycle 按标签加入块表
        blocks.put(done.name,done); // 把 done 按标签加入块表
        return true; // 告诉调用者这次尝试成功了
    } // run 处理完毕
} // CycleReduction 的定义到这里结束

final class SignedCycle { // 处理带符号余数递推的方向和幅度
    private final String key,numerator; // 保存跨轮变量名，以及取余之前的表达式名
    private final int modulus; // 保存重复用于取余的除数
    private final Optimizer ir; // 保存共享的优化器，生成临时名和调用其他优化时用它
    private String stride,absoluteSum; // 记录一个周期的变化量和用于检查范围的绝对值之和

    private SignedCycle(Optimizer ir,String key,String numerator,int modulus) { // 保存递推状态与参与取余的表达式
        this.key=key; this.numerator=numerator; this.modulus=modulus; this.ir=ir; // 保存传入的 key，供后面的方法使用
    } // 构造完成，后面可以使用这个对象

    static SignedCycle match(Optimizer ir,Loop l,String key) { // 从循环体识别适用的带符号更新
        Set<String> related=new HashSet<>(); // 用集合记录相关的名字
        related.add(key); // 把 key 加入 related
        SignedCycle plan=null; // 先用 null 表示 plan 还没确定
        for (String line:l.instructions()) { // 按原顺序检查循环体里的每条计算指令
            int at=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            if (at<=0) return null; // 如果 at 不超过 0，就返回 null
            String name=line.substring(0,at),rhs=line.substring(at+3); // 拆出结果名和右式，方便沿依赖关系往回找
            Matcher use=REGISTER.matcher(rhs); // 准备找出这段文字里所有以 % 开头的名字
            int n=0; // 把 n 设为 0
            while (use.find()) if (related.contains(use.group())) n++; // 在这条指令里继续查找寄存器名
            if (n==0) continue; // 如果 n 为零，就跳过这一项
            if (plan!=null) return null; // 如果 plan 已经有值，就返回 null
            Matcher op=BINARY.matcher(rhs),sel=CHOICE.matcher(rhs); // 分别匹配整数二元运算和整数 select
            if (name.equals(l.next().get(key))) { // 这里处理 name 与 key 的回边值相同的情况
                if (!op.matches() || !op.group(1).equals("srem") || !related.contains(op.group(2))) return null; // 如果没有匹配到整数二元运算或操作不是 srem 或 related 中没有左操作数，就返回 null
                Integer m=constant(op.group(3)); // 检查右操作数能否直接读成整数常量
                if (m==null || Math.abs(m)<2) return null; // 如果 m 还没确定或 Math.abs(m) 小于 2，就返回 null
                plan=new SignedCycle(ir,key,op.group(2),Math.abs(m)); // 处理带符号余数递推的方向和幅度
            } else if (n==1 && op.matches() && (op.group(1).equals("add") // 检查整数二元运算的格式和操作数
                    || (op.group(1).equals("sub") && related.contains(op.group(2))))) { // 也要检查操作是 sub、related 中有左操作数
            } else if (!(n==2 && sel.matches() && related.contains(sel.group(2)) // 检查整数 select 的格式和操作数
                    && related.contains(sel.group(3)))) return null; // 没有找到合适的结果，交给调用者尝试其他办法
            related.add(name); // 把 name 加入 related
        } // 对 line 的处理结束，继续看下一项
        for (var entry:l.next().entrySet()) // 逐项取出 l.next() 里的键和对应的值
            if (related.contains(entry.getValue())!=entry.getKey().equals(key)) return null; // 检查是否包含需要检查的内容，满足条件时不再尝试，返回 null
        return plan; // 返回 plan，供调用者继续使用
    } // match 处理完毕

    private String op(BasicBlock b,String rhs) { return ir.emit(b.lines,rhs); } // 向指定块写出指令并取得结果名
    private String magnitude(BasicBlock b,String x) { // 生成计算数值幅度的指令
        String mask=op(b,"ashr i32 "+x+", 31"); // 将符号位铺满，负数得到全 1，其他数得到 0
        String flipped=op(b,"xor i32 "+x+", "+mask); // 找出 x 和 mask 不同的位
        return op(b,"sub i32 "+flipped+", "+mask); // 用 flipped 减去 mask，返回结果名
    } // magnitude 处理完毕

    private String accumulate(BasicBlock start,BasicBlock header,BasicBlock b,String type,String action,String x) { // 通过 phi 累积当前周期的观测量
        String prev=ir.fresh(),next=ir.fresh(); // 给上一轮的状态和这一轮的更新结果分别取名
        header.lines.add(0,prev+" = phi "+type+" [ 0, %"+start.name+" ], [ "+next+", %"+b.name+" ]"); // 为每条来边列出对应的值，运行时只取其中一个
        b.lines.add(next+" = "+action+" "+type+" "+prev+", "+x); // 把结果名和改写后的表达式拼成一条指令
        return next; // 返回下一轮使用的值
    } // accumulate 处理完毕

    String observe(BasicBlock anchor,BasicBlock probe,BasicBlock verify, // 让探测块兼任循环头，收集周期变化
                   Map<String,String> saved,Map<String,String> names) { // saved 提供开始时的值，names 负责查试跑时换过的名字
        return observe(anchor,probe,probe,verify,saved,names); // 试跑只用一个块时，让它同时承担判断和执行的工作
    } // observe 处理完毕

    String observe(BasicBlock anchor,BasicBlock header,BasicBlock probe,BasicBlock verify, // 在试跑一个周期时记录变化，再到验证块检查能否跳过后续周期
                   Map<String,String> saved,Map<String,String> names) { // 对照试跑前后的两套名字，追踪同一个累积量
        String x=op(probe,"sub i32 "+renameValues(numerator,names)+", "+names.get(key)); // 换成这份副本的名字，再生成对应的指令
        String absolute=magnitude(probe,x); // 生成计算数值幅度的指令
        absoluteSum=accumulate(anchor,header,probe,"i64","add",op(probe,"zext i32 "+absolute+" to i64")); // 通过 phi 累积当前周期的观测量
        String mask=accumulate(anchor,header,probe,"i32","or",absolute); // 通过 phi 累积当前周期的观测量
        stride=accumulate(anchor,header,probe,"i64","add",op(probe,"sext i32 "+x+" to i64")); // 通过 phi 累积当前周期的观测量
        String small=op(verify,"icmp ule i32 "+mask+", "+(2147483648L-modulus)); // 按无符号数判断左边是否小于等于右边
        String seed=op(verify,"icmp ult i32 "+magnitude(verify,saved.get(key))+", "+modulus); // 按无符号数判断左边是否小于右边
        return op(verify,"and i1 "+small+", "+seed); // 所有条件都成立才通过，返回结果名
    } // observe 处理完毕

    String monotone(BasicBlock b) { // 比较绝对值总和与净变化量，判断是否同向
        String positive=op(b,"icmp eq i64 "+absoluteSum+", "+stride); // 判断 absoluteSum 是否等于 stride
        String inverse=op(b,"sub i64 0, "+stride); // 取 stride 的相反数
        String negative=op(b,"icmp eq i64 "+absoluteSum+", "+inverse); // 判断 absoluteSum 是否等于 inverse
        return op(b,"or i1 "+positive+", "+negative); // 任一条件成立就通过，返回结果名
    } // monotone 处理完毕

    String skip(BasicBlock b,String current,String times64) { // 根据周期变化和重复次数推进当前状态
        String delta=op(b,"mul i64 "+stride+", "+times64); // 让 stride 乘以 times64
        String seed=op(b,"sext i32 "+current+" to i64"); // 保留符号，把 current 从 i32 转为 i64
        String sum=op(b,"add i64 "+delta+", "+seed); // 让 delta 加上 seed
        String result=op(b,"srem i64 "+sum+", "+modulus); // 取 sum 除以 modulus 的余数
        return op(b,"trunc i64 "+result+" to i32"); // 只保留低位，把 result 从 i64 转为 i32
    } // skip 处理完毕
} // SignedCycle 的定义到这里结束

final class OrbitReduction { // 识别循环状态的重复轨迹并加速后续迭代
    private static final Pattern REG=Pattern.compile("%[A-Za-z_.$][A-Za-z0-9_.$]*"); // 定义正则，后面用来识别寄存器名
    private static final Pattern SELECT=Pattern.compile("select i1 (%\\w+), i32 (\\S+), i32 (\\S+)"); // 定义正则，后面用来识别条件选择
    private static final Pattern TARGET=Pattern.compile("label %(\\w+)"); // 定义正则，后面用来识别跳转目标
    private static final Pattern SLOT=Pattern.compile("%\\w+ = getelementptr \\[(\\d+) x i32\\], ptr \\S+, i32 0, i32 (\\S+)"); // 定义正则，后面用来识别内存分配
    private final Optimizer ir; // 保存共享的优化器，生成临时名和调用其他优化时用它

    OrbitReduction(Optimizer ir) { this.ir=ir; } // 保存当前优化器，准备生成控制流

    static boolean additive(Loop l,String key) { // 检查指定状态是否只通过加性更新传播
        Set<String> dependent=new HashSet<>(); // 用集合记录依赖当前值的项
        dependent.add(key); // 把 key 记入依赖当前值的项的集合
        for (String line:l.instructions()) { // 按原顺序检查循环体里的每条计算指令
            int at=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            String rhs=line.substring(at+3); // 跳过等号和空格，只保留右侧的计算内容
            Matcher use=REG.matcher(rhs); // 准备找出这段文字里所有以 % 开头的名字
            int count=0; // 把次数设为 0
            while (use.find()) if (dependent.contains(use.group())) count++; // 在这条指令里继续查找寄存器名
            if (count==0) continue; // 如果 count 为零，就跳过这一项
            Matcher op=BINARY.matcher(rhs), sel=SELECT.matcher(rhs); // 分别匹配整数二元运算和条件选择
            if (op.matches() && count==1 && (op.group(1).equals("add") || // 检查整数二元运算的格式和操作数
                    (op.group(1).equals("sub") && dependent.contains(op.group(2))))) { // 减法只有左边依赖旧值时才能按累加的方式追踪
                dependent.add(line.substring(0,at)); // 收集依赖当前值的项，留给后面统一处理
            } else if (sel.matches() && count==2 && dependent.contains(sel.group(2)) && dependent.contains(sel.group(3))) { // 检查条件选择的格式和操作数
                dependent.add(line.substring(0,at)); // 收集依赖当前值的项，留给后面统一处理
            } else return false; // 返回假，表示这个条件不成立
        } // 对 line 的处理结束，继续看下一项
        for (var e:l.next().entrySet()) // 逐项取出 l.next() 里的键和对应的值
            if (dependent.contains(e.getValue())!=e.getKey().equals(key)) return false; // 检查是否包含需要检查的内容，满足条件时返回假
        return true; // 返回真，表示这个条件成立
    } // additive 处理完毕

    private int phase(Loop l) { // 计算下标引起的重复周期
        String next=l.next().get(l.index()); // 查找下一轮要接着用的值，对应循环下标
        int period=1; // 把周期设为 1
        for (String line:l.instructions()) { // 按原顺序检查循环体里的每条计算指令
            int at=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            if (at<=0 || line.contains("undef") || line.contains("poison")) return 0; // 如果 at 不超过 0 或 line 中有 “undef”或 line 中有 “poison”，就返回零
            String rhs=line.substring(at+3); // 跳过等号和空格，只保留右侧的计算内容
            if (!BINARY.matcher(rhs).matches() && !rhs.startsWith("select ") && !rhs.startsWith("icmp ") // 检查整数二元运算的格式和操作数
                    && !rhs.startsWith("load i32, ptr ") && !rhs.startsWith("getelementptr ") // 读取整数和计算地址也可以出现在这一段里
                    && !rhs.startsWith("zext ") && !rhs.startsWith("and ") && !rhs.startsWith("or ") // 扩位和这些逻辑运算也在允许识别的指令范围里
                    && !ir.scalarCalls.readOnly(rhs)) return 0; // 返回 0
            Matcher use=REG.matcher(rhs); // 准备找出这段文字里所有以 % 开头的名字
            while (use.find()) { // 在这条指令里继续查找寄存器名
                if (use.group().equals(next)) return 0; // 如果 use 匹配的内容与 next 相同，就返回零
                if (!use.group().equals(l.index()) || line.substring(0,at).equals(next)) continue; // 检查表达式与循环下标的关系，有一项不合要求就跳到下一轮
                Matcher m=BINARY.matcher(rhs); // 按整数二元运算的格式匹配，提取运算符和左右两项
                if (!m.matches() || !m.group(1).equals("srem") || !m.group(2).equals(l.index())) return 0; // 如果没有匹配到整数二元运算或操作不是 srem 或左操作数与循环下标不同，就返回零
                Integer d=constant(m.group(3)); // 检查右操作数能否直接读成整数常量
                if (d==null || d<1 || d>16384) return 0; // 如果 d 还没确定或 d 小于 1 或 d 大于 16384，就返回零
                int a=period,b=d; // 把当前周期和新除数交给下面的最大公约数计算
                while (b!=0) { int rem=a%b; a=b; b=rem; } // 只要 b 不为零就继续下一步
                period=(period/a)*d; // 根据步长和重复间隔算出共同周期
                if (period>16384) return 0; // 如果 period 大于 16384，就返回零
            } // 重新检查循环条件，决定是否继续
        } // 对 line 的处理结束，继续看下一项
        for (var e:l.next().entrySet()) if (!e.getKey().equals(l.index()) && // 逐项取出 l.next() 里的键和对应的值
                (e.getValue().equals(l.index()) || e.getValue().equals(next))) return 0; // 返回 0
        return period; // 返回周期
    } // phase 处理完毕

    private String op(BasicBlock b,String rhs) { return ir.emit(b.lines,rhs); } // 在目标块生成用于状态更新的指令

    private int capacity(Loop l,List<String> exact,int period) { // 估算相位和需要精确比较的状态组合数
        long space=period; // 把 period 作为当前的 space
        for (String state:exact) { // 从必须精确匹配的状态中逐个取出 state
            String name=l.next().get(state); // 查找下一轮要接着用的值，对应 state
            long size=constant(name)!=null || name.equals(state)?1:0; // name 的整数值已经有值或 name 与 state 相同时取 1，否则取 0
            for (String line:l.instructions()) if (line.startsWith(name+" = srem i32 ")) { // 按原顺序检查循环体里的每条计算指令
                Integer m=constant(line.substring(line.lastIndexOf(", ")+2)); // 检查这个操作数能否直接读成整数常量
                if (m!=null) size=2*Math.abs((long)m)-1; // 若 m 已经有值，就根据前面的值计算大小
            } // 这个分支到这里结束
            if (size<=0 || size>Integer.MAX_VALUE/space) return Integer.MAX_VALUE; // 如果 size 不超过 0 或 size 大于整数上限/space，就返回整数上限
            space*=size; // 把当前因子乘进 space
        } // 对 state 的处理结束，继续看下一项
        return (int)space; // 返回 (int)space
    } // capacity 处理完毕

    void run(Map<String,BasicBlock> blocks,Loop l,BasicBlock fast) { // 先确认会影响下一步的状态确实重复，再算可以跨过多少整圈
        if (!l.start().equals("0") || l.initial().size()<2 || l.initial().size()>4 // 检查循环体长度和处理成本
                || l.initial().containsValue("undef") || l.next().containsValue("undef") // 初值或下一轮的值未定义，就无法验证周期是否真的重复
                || l.instructions().size()>48 || l.limit().equals("undef")) return; // 提前结束当前方法
        Integer n=constant(l.limit()); // 检查循环的终止边界是不是已知整数
        if (n!=null && n<16384) return; // 如果 n 已经有值且 n 小于 16384，就提前返回
        int period=phase(l); // 计算下标引起的重复周期
        if (period==0) return; // 如果 period 为零，就提前返回
        if (period>1 && IndexedRecurrence.analyze(l.index(),l.initial(),l.next(),l.instructions(),0)!=null) // 检查周期长度是否合适，满足条件时提前返回
            return; // 提前结束当前方法
        Set<String> sums=new LinkedHashSet<>(); // 用集合记录累加项
        Map<String,SignedCycle> modular=new LinkedHashMap<>(); // 建表记录取模关系
        List<String> exact=new ArrayList<>(); // 准备存放必须精确匹配的状态
        for (String key:l.initial().keySet()) if (!key.equals(l.index())) { // 逐个检查循环头里需要从上一轮传过来的值
            if (additive(l,key)) sums.add(key); // 若 additive 的检查通过，就把 key 加入 sums
            else { // 不能直接按增量相加时，再检查是不是带符号取余的递推
                SignedCycle plan=SignedCycle.match(ir,l,key); // 从循环体识别适用的带符号更新
                if (plan==null) exact.add(key); // 若 plan 还没确定时，把 key 加入 exact
                else modular.put(key,plan); // 记下取模关系，按 key 查找
            } // 这个分支到这里结束
        } // 这个分支到这里结束
        if (exact.isEmpty() && !modular.isEmpty()) { // 这里处理必须精确匹配的状态为空且取模关系不为空的情况
            String key=modular.keySet().iterator().next(); // 取得回边传入的新值
            exact.add(key); // 把 key 加入 exact
            modular.remove(key); // 从 modular 去掉 key
        } // 这个分支到这里结束
        PeriodicMap affine=null; // 先用 null 表示 affine 还没确定
        if (exact.size()>=2) { // 这里处理必须精确匹配的状态的数量至少为 2 的情况
            for (String key:exact) { // 从必须精确匹配的状态中逐个取出 key
                affine=PeriodicMap.forOrbit(ir,l,key); // 为重复轨迹的分析匹配状态变换
                if (affine!=null) break; // 如果 affine 已经有值，就停止这次查找
            } // 对 key 的处理结束，继续看下一项
            if (affine!=null) exact.remove(affine.state); // 若 affine 已经有值，就从 exact 去掉 affine.state
        } // 这个分支到这里结束
        if (exact.isEmpty()) return; // 如果必须精确匹配的状态为空，就提前返回
        int estimate=capacity(l,exact,period); // 估算相位和需要精确比较的状态组合数
        if (exact.size()==1 && sums.isEmpty() && modular.isEmpty() && affine==null) { // 这里处理必须精确匹配的状态的数量只有一个且 sums 为空且取模关系为空且 affine 还没确定的情况
            if (estimate>1048576 || ModularRecurrence.analyze(l.index(),l.initial(),l.next(),l.instructions())!=null) // 检查表达式与循环下标的关系，有一项不合要求就提前返回
                return; // 提前结束当前方法
            String edge=terminator(l.before()); // 取出块末指令，看下一步跳到哪里或返回什么
            if (!edge.equals("br label %"+fast.name) // 检查循环头与相邻块的关系
                    && !edge.endsWith(", label %"+fast.name+", label %"+l.head().name)) return; // 提前结束当前方法
        } // 这个分支到这里结束
        if (sums.isEmpty() && modular.isEmpty() && affine==null && estimate>1048576) return; // 检查所需信息是否齐全，满足条件时提前返回
        String state=exact.get(0); // 查找必须精确匹配的状态，用 0 定位
        String id=ir.fresh().substring(6); // 从 ir.fresh() 截出编号
        BasicBlock before=l.before(), dispatch=new BasicBlock("p6default"+id), // 保留原入口，并准备一个块让不合条件的情况走原路径
                anchor=new BasicBlock("p6anchor"+id), probe=new BasicBlock("p6probe"+id), // 一个块保存起点，另一个块往前执行以寻找重复状态
                test=new BasicBlock("p6test"+id), found=new BasicBlock("p6repeat"+id); // 用判断块确认是否重复，再从命中块处理完整周期
        Map<String,String> saved=new LinkedHashMap<>(), names=new LinkedHashMap<>(), after=new LinkedHashMap<>(); // 分别记录保存下来的状态、原名和新值的对应关系、更新后的值
        for (String key:l.initial().keySet()) { // 逐个检查循环头里需要从上一轮传过来的值
            saved.put(key,ir.fresh()); // 记下保存下来的状态，按 key 查找
            names.put(key,ir.fresh()); // 为这份副本中的结果分配新名字，避免和原定义冲突
        } // 对 key 的处理结束，继续看下一项
        names.put(l.condition(),"true"); // 登记替换关系，后面用真代替 l 的循环条件
        for (String line:l.instructions()) { // 按原顺序检查循环体里的每条计算指令
            String dest=line.substring(0,line.indexOf(" = ")); // 取等号左侧定义的结果名
            names.put(dest,ir.fresh()); // 为这份副本中的结果分配新名字，避免和原定义冲突
            probe.lines.add(renameValues(line,names)); // 复制这条指令，同时换成当前路径的新名字
        } // 对 line 的处理结束，继续看下一项
        for (String key:l.initial().keySet()) { // 逐个检查循环头里需要从上一轮传过来的值
            String value=renameValues(l.next().get(key),names); // 按新旧名字对照表改写当前用到的名字
            after.put(key,value); // 把 key 对应的值更新为 value
            anchor.lines.add(saved.get(key)+" = phi i32 [ "+l.initial().get(key)+", %"+before.name+" ], [ "+value+", %"+test.name+" ]"); // 把初次进入和回跳时的值合到一起
            probe.lines.add(anchor.lines.size()-1,names.get(key)+" = phi i32 [ "+saved.get(key)+", %" // 为每条来边列出对应的值，运行时只取其中一个
                    +anchor.name+" ], [ "+value+", %"+probe.name+" ]"); // 试跑继续时，从上一轮试跑结束的位置接着算
        } // 对 key 的处理结束，继续看下一项
        String original=before.lines.remove(before.lines.size()-1); // 移除指定位置的项，把取出的内容留给 original
        dispatch.lines.add(original); // 把当前项加入 dispatch 的指令
        Matcher target=TARGET.matcher(original); // 尝试匹配跳转目标
        while (target.find()) { // 在这条指令里继续查找跳转目标
            BasicBlock block=blocks.get(target.group(1)); // 按跳转目标找当前块
            for (int j=0;j<block.lines.size() && block.lines.get(j).contains(" = phi ");j++) // 按下标逐行扫描当前块，注意末尾跳转和普通计算的分界
                block.lines.set(j,block.lines.get(j).replace(", %"+before.name+" ]",", %"+dispatch.name+" ]")); // 更新这条指令中已改变的名字或跳转目标
        } // 重新检查循环条件，决定是否继续
        String enter=op(before,"icmp sge i32 "+l.limit()+", 16384"); // 判断左边是否大于等于右边
        String cap=op(before,"lshr i32 "+l.limit()+", 7"); // 逻辑右移，高位补零，结果记作 cap
        if (exact.size()>1 && estimate<Integer.MAX_VALUE) { // 这里处理必须精确匹配的状态的数量大于 1 且 estimate 小于整数上限的情况
            String small=op(before,"lshr i32 "+l.limit()+", 5"); // 逻辑右移，高位补零，结果记作 small
            String enough=op(before,"icmp ule i32 "+estimate+", "+small); // 按无符号数判断 estimate 是否小于等于 small
            String extended=op(before,"lshr i32 "+l.limit()+", 4"); // 逻辑右移，高位补零，结果记作 extended
            cap=op(before,"select i1 "+enough+", i32 "+extended+", i32 "+cap); // enough 为真时取 extended，否则取 cap
        } // 这个分支到这里结束
        if (exact.size()==1 && period==1) for (String line:l.instructions()) { // 这里处理必须精确匹配的状态的数量只有一个且 period 等于 1 的情况
            Matcher ptr=SLOT.matcher(line); // 尝试匹配内存分配
            if (ptr.matches() && ptr.group(2).equals(state)) { // 匹配到内存分配且 ptr 匹配出的第 2 项与 state 相同时进入这个分支
                Integer size=constant(ptr.group(1)); // 检查槽名能否直接读成整数常量
                if (size!=null && size>0 && size<=Integer.MAX_VALUE/8) { // 这里处理 size 已经有值且 size 大于 0 且 size 不超过整数上限/8 的情况
                    long extended=3L*size+256; // 用 3L*size 加上 256
                    String small=op(before,"icmp sge i32 "+l.limit()+", "+(8*size)); // 判断左边是否大于等于右边
                    cap=op(before,"select i1 "+small+", i32 "+extended+", i32 "+cap); // small 为真时取 extended，否则取 cap
                } // 这个分支到这里结束
                break; // 退出这层循环，不再检查后面的项
            } // 这个分支到这里结束
            if (!line.startsWith(l.next().get(state)+" = srem i32 ")) continue; // 检查取余的输入和用途，满足条件时跳到下一轮
            String m=line.substring(line.lastIndexOf(", ")+2); // 从 line 截出后面要分析的部分
            if (l.initial().containsKey(m) || m.equals(l.condition()) // 检查所需名字是否已经登记
                    || l.instructions().stream().anyMatch(s->s.startsWith(m+" = "))) break; // 退出这层循环，不再检查后面的项
            String extended=op(before,"lshr i32 "+l.limit()+", 4"); // 逻辑右移，高位补零，结果记作 extended
            String allowance=op(before,"lshr i32 "+l.limit()+", "+(modular.isEmpty()?6:5)); // 逻辑右移，高位补零，结果记作 allowance
            String small=op(before,"icmp ule i32 "+m+", "+allowance); // 按无符号数判断 m 是否小于等于 allowance
            cap=op(before,"select i1 "+small+", i32 "+extended+", i32 "+cap); // small 为真时取 extended，否则取 cap
        } // 对 line 的处理结束，继续看下一项
        if (exact.size()==1 && period>1 && estimate<=16777216) { // 检查周期长度是否合适
            String allowance=op(before,"lshr i32 "+l.limit()+", 4"); // 逻辑右移，高位补零，结果记作 allowance
            String enough=op(before,"icmp ule i32 "+estimate+", "+allowance); // 按无符号数判断 estimate 是否小于等于 allowance
            String longer=op(before,"lshr i32 "+l.limit()+", 3"); // 逻辑右移，高位补零，结果记作 longer
            cap=op(before,"select i1 "+enough+", i32 "+longer+", i32 "+cap); // enough 为真时取 longer，否则取 cap
        } // 这个分支到这里结束
        String circular=null; // 先用 null 表示 circular 还没确定
        if (exact.size()==1 && period==1) { // 这里处理必须精确匹配的状态的数量只有一个且 period 等于 1 的情况
            int d=ir.recurrences.permutationSize(l,state); // 根据系数与模数的公因数判断置换规模
            if (d>256) { // 这里处理 d 大于 256 的情况
                circular=op(before,"icmp ult i32 "+l.initial().get(state)+", "+d); // 按无符号数判断左边是否小于右边
                String longRun=op(before,"icmp sge i32 "+l.limit()+", "+(12*d)); // 判断左边是否大于等于右边
                String fullRun=op(before,"and i1 "+circular+", "+longRun); // 所有条件都成立才通过
                cap=op(before,"select i1 "+fullRun+", i32 "+d+", i32 "+cap); // fullRun 为真时取 d，否则取 cap
            } // 这个分支到这里结束
        } // 这个分支到这里结束
        before.lines.add("br i1 "+enter+", label %"+anchor.name+", label %"+dispatch.name); // 条件为真就去 anchor，否则去 dispatch
        String first=saved.get(l.index()), end=after.get(l.index()); // 比较试跑前后的下标，得到这次走了多远
        String twice=op(anchor,"add i32 "+first+", "+first); // 把 first 加倍
        String bound=op(anchor,"add i32 "+twice+", 256"); // 让 twice 加上 256
        String shorter=op(anchor,"icmp slt i32 "+bound+", "+cap); // 判断 bound 是否小于 cap
        String stop=op(anchor,"select i1 "+shorter+", i32 "+bound+", i32 "+cap); // shorter 为真时取 bound，否则取 cap
        if (circular!=null) stop=op(anchor,"select i1 "+circular+", i32 "+cap+", i32 "+stop); // 若 circular 已经有值，就 circular 为真时取 cap，否则取 stop
        anchor.lines.add("br label %"+probe.name); // 让当前块直接跳到 probe
        String same=op(probe,"icmp eq i32 "+after.get(state)+", "+saved.get(state)); // 检查两边是否相等
        for (int i=1;i<exact.size();i++) { // 用 i 逐项遍历必须精确匹配的状态
            String member=exact.get(i); // 查找必须精确匹配的状态，用 i 定位
            String equal=op(probe,"icmp eq i32 "+after.get(member)+", "+saved.get(member)); // 检查两边是否相等
            same=op(probe,"and i1 "+same+", "+equal); // 所有条件都成立才通过
        } // 本轮处理完，更新 i 再检查循环条件
        String steps=op(probe,"sub i32 "+end+", "+first); // 用 end 减去 first
        if (period>1) { // 这里处理 period 大于 1 的情况
            String offset=op(probe,"srem i32 "+steps+", "+period); // 取 steps 除以 period 的余数
            String aligned=op(probe,"icmp eq i32 "+offset+", 0"); // 判断 offset 是否等于 0
            same=op(probe,"and i1 "+same+", "+aligned); // 所有条件都成立才通过
        } // 这个分支到这里结束
        String full=op(probe,"icmp eq i32 "+end+", "+stop); // 判断 end 是否等于 stop
        String done=op(probe,"or i1 "+same+", "+full); // 任一条件成立就通过
        BasicBlock retry=new BasicBlock("p6retry"+id); // 新建保存 retry 路径指令的基本块
        BasicBlock accept=found; // 把 found 作为当前的 accept
        if (!modular.isEmpty() || affine!=null) { // 这里处理取模关系不为空或 affine 已经有值的情况
            accept=new BasicBlock("p6signed"+id); // 新建保存 accept 路径指令的基本块
            String valid=affine==null?null:affine.observe(anchor,probe,accept,saved,names); // 观测一轮更新并累计变换所需的量，条件不符就留空
            for (SignedCycle p:modular.values()) { // 逐个取出 modular 里保存的内容
                String ok=p.observe(anchor,probe,accept,saved,names); // 让探测块兼任循环头，收集周期变化
                valid=valid==null?ok:op(accept,"and i1 "+valid+", "+ok); // 根据条件决定是否所有条件都成立才通过
            } // 对 p 的处理结束，继续看下一项
            accept.lines.add("br i1 "+valid+", label %"+found.name+", label %"+dispatch.name); // 条件为真就去 found，否则去 dispatch
            blocks.put(accept.name,accept); // 把 accept 按标签加入块表
        } // 这个分支到这里结束
        probe.lines.add("br i1 "+done+", label %"+retry.name+", label %"+probe.name); // 条件为真就去 retry，否则去 probe
        retry.lines.add("br i1 "+same+", label %"+accept.name+", label %"+test.name); // 条件为真就去 accept，否则去 test
        String more=op(test,"icmp slt i32 "+end+", "+cap); // 判断 end 是否小于 cap
        test.lines.add("br i1 "+more+", label %"+anchor.name+", label %"+dispatch.name); // 条件为真就去 anchor，否则去 dispatch

        String left=op(found,"sub i32 "+l.limit()+", "+end); // 计算循环边界减 end，结果记作 left
        String times=op(found,"sdiv i32 "+left+", "+steps); // 求 left 除以 steps 的整数商
        String times64=null; // 先用 null 表示 times64 还没确定
        if (!modular.isEmpty()) { // 这里处理取模关系不为空的情况
            String moreThanOne=op(found,"icmp sgt i32 "+times+", 1"); // 判断 times 是否大于 1
            String fewer=op(found,"sub i32 "+times+", 1"); // 用 times 减去 1
            String keepLast=op(found,"select i1 "+moreThanOne+", i32 "+fewer+", i32 0"); // 用 select 根据条件取值，结果记作 keepLast
            String forward=null; // 先用 null 表示 forward 还没确定
            for (SignedCycle p:modular.values()) { // 逐个取出 modular 里保存的内容
                String ok=p.monotone(found); // 比较绝对值总和与净变化量，判断是否同向
                forward=forward==null?ok:op(found,"and i1 "+forward+", "+ok); // 根据条件决定是否所有条件都成立才通过
            } // 对 p 的处理结束，继续看下一项
            times=op(found,"select i1 "+forward+", i32 "+times+", i32 "+keepLast); // forward 为真时取 times，否则取 keepLast
            times64=op(found,"zext i32 "+times+" to i64"); // 高位补零，把 times 从 i32 转为 i64
        } // 这个分支到这里结束
        BasicBlock output=affine==null?found:new BasicBlock("p6affine"+id); // 按“affine 还没确定”的判断结果选择 output 的取值
        int pos=0; // 把位置设为 0
        for (String key:l.initial().keySet()) { // 逐个检查循环头里需要从上一轮传过来的值
            String value=after.get(key); // 查找更新后的值，用 key 定位
            if (affine!=null && affine.state.equals(key)) // 检查所需信息是否齐全
                value=affine.skip(found,output,l.head(),times,saved.get(key),value); // 把一个周期的变换重复应用多次
            else if (modular.containsKey(key)) value=modular.get(key).skip(found,value,times64); // 若 modular 中有 key，就根据周期变化和重复次数推进当前状态
            else if (sums.contains(key) || key.equals(l.index())) { // 这里处理 sums 中有 key 或 key 与循环下标相同的情况
                String delta=key.equals(l.index())?steps:op(found,"sub i32 "+value+", "+saved.get(key)); // 根据条件决定是否用左边的值减去右边的值
                String change=op(found,"mul i32 "+times+", "+delta); // 让 times 乘以 delta
                value=op(found,"add i32 "+value+", "+change); // 让 value 加上 change
            } // 这个分支到这里结束
            l.head().lines.set(pos,l.head().lines.get(pos)+", [ "+value+", %"+output.name+" ]"); // 把改写后的内容放回循环头的指令的对应位置
            pos++; // 把位置加一
        } // 对 key 的处理结束，继续看下一项
        if (affine!=null) blocks.put(output.name,output); // 若 affine 已经有值，就把 output 按标签加入块表
        found.lines.add("br label %"+(affine==null?l.head():output).name); // 把当前路径接到指定的目标块
        for (BasicBlock block:List.of(dispatch,anchor,probe,retry,test,found)) blocks.put(block.name,block); // 逐个处理这几个新块，按名字登记到块表，把 block 按标签加入块表
    } // run 处理完毕
} // OrbitReduction 的定义到这里结束

final class PeriodicMap { // 把一个周期的取模更新整理成可复合的变换
    private static final Pattern VARIABLE=Pattern.compile("%[A-Za-z_.$][A-Za-z0-9_.$]*"); // 定义正则，后面用来识别变量名
    private record Term(boolean subtract,String operand) {} // 记录一个操作数以及它是否作为减项
    final String state; // 记录每经过一个周期要更新的变量
    final Map<String,String> inputs=new HashMap<>(); // 建表记录各个输入值
    private final List<Term> terms=new ArrayList<>(); // 准备存放参与计算的各项
    private final Optimizer ir; // 保存共享的优化器，生成临时名和调用其他优化时用它
    private String multiplier="1"; // 把乘数设为 1
    private String product,numerator,coefficient; // 区分乘积、取余前的值和整个周期对旧值的放大倍数
    private int modulus; // 记录模数，零表示没有取余步骤

    private PeriodicMap(Optimizer ir,String state) { this.ir=ir;this.state=state; } // 记录目标状态与生成上下文

    static void tryFold(Optimizer ir,Map<String,BasicBlock> blocks,Loop l) { // 对单状态取余循环尝试周期合并
        if (l.initial().size()!=2 || l.instructions().size()>32 || l.initial().containsValue("undef") // 检查循环体长度和处理成本
                || constant(l.start())==null || l.limit().equals("undef")) return; // 提前结束当前方法
        String key=l.initial().keySet().stream().filter(k->!k.equals(l.index())).findFirst().orElseThrow(); // 除去下标，找出另一个会从上轮传来的变量
        String last=l.next().get(key); // 查找下一轮要接着用的值，对应 key
        if (l.instructions().stream().noneMatch(s->s.startsWith(last+" = srem i32 "))) return; // 检查取余的输入和用途，满足条件时提前返回
        if (ModularRecurrence.analyze(l.index(),l.initial(),l.next(),l.instructions())!=null) return; // 检查表达式与循环下标的关系，满足条件时提前返回
        PeriodicMap plan=new PeriodicMap(ir,key); // 把一个周期的取模更新整理成可复合的变换
        if (plan.match(l,last,false)) new CycleReduction(ir).run(blocks,l,l.head(),null,plan); // 若 match 的检查通过，就结合可选的周期映射构造探测、跳步和收尾
    } // tryFold 处理完毕

    static PeriodicMap forOrbit(Optimizer ir,Loop l,String key) { // 为重复轨迹的分析匹配状态变换
        String last=l.next().get(key); // 查找下一轮要接着用的值，对应 key
        boolean wrap=l.instructions().stream().noneMatch(s->s.startsWith(last+" = srem i32 ")); // 检查是否没有任何一项符合条件
        PeriodicMap plan=new PeriodicMap(ir,key); // 把一个周期的取模更新整理成可复合的变换
        if (!plan.match(l,last,wrap) || plan.product==null) return null; // 如果 match 的检查未通过或 plan.product 还没确定时，返回 null
        for (var e:l.next().entrySet()) if (!e.getKey().equals(key) // 逐项取出 l.next() 里的键和对应的值
                && (e.getValue().equals(key) || plan.inputs.containsKey(e.getValue()))) return null; // 没有找到合适的结果，交给调用者尝试其他办法
        return plan; // 返回 plan，供调用者继续使用
    } // forOrbit 处理完毕

    private boolean match(Loop l,String last,boolean wrap) { // 分解倍率、加减项和模数，验证输入依赖
        String prev=state; // 把 state 作为前一个值
        Set<String> dependent=new HashSet<>(); // 用集合记录依赖当前值的项
        dependent.add(state); // 把 state 记入依赖当前值的项的集合
        for (String line:l.instructions()) { // 按原顺序检查循环体里的每条计算指令
            int at=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            if (at<0) return false; // 如果这行没有定义新值，就返回假
            String dest=line.substring(0,at),rhs=line.substring(at+3); // 取出本行定义的值以及它是怎么算出来的
            Matcher m=VARIABLE.matcher(rhs); // 尝试匹配变量名
            int uses=0; // 把 uses 设为 0
            while (m.find()) if (dependent.contains(m.group())) uses++; // 在这条指令里继续查找变量名
            if (uses==0) continue; // 如果 uses 为零，就跳过这一项
            Matcher op=BINARY.matcher(rhs); // 按整数二元运算的格式匹配，提取运算符和左右两项
            if (uses!=1 || !op.matches() || modulus!=0) return false; // 如果 uses 不等于 1 或没有匹配到整数二元运算或 modulus 不为零，就返回假
            String a=op.group(2), b=op.group(3), kind=op.group(1); // 从匹配结果中分别取出左操作数、右操作数、运算符
            if (prev.equals(b) && (kind.equals("mul") || kind.equals("add"))) { b=a;a=prev; } // prev 与 b 相同且操作是 mul 或操作是 add 时，把 b 改为 a，把 a 改为 prev
            if (!prev.equals(a)) return false; // 如果 prev 与 a 不同，就返回假
            if (!wrap && dest.equals(last)) { // 这里处理标记 wrap 为假且 dest 与 last 相同的情况
                Integer d=constant(b); // 检查 b 能否直接读成整数常量
                if (!kind.equals("srem") || d==null || d<2) return false; // 如果操作不是 srem 或 d 还没确定或 d 小于 2，就返回假
                modulus=d; // 把 d 作为模数
                numerator=prev; // 把 prev 作为当前的 numerator
            } else if (kind.equals("mul") && prev.equals(state)) { // 这里处理操作是 mul 且 prev 与 state 相同的情况
                multiplier=b; // 把 b 作为乘数
                product=dest; // 把 dest 作为乘积
            } // 这个分支到这里结束
            else if ((kind.equals("add") || kind.equals("sub")) && terms.size()<4) // 加减法可以拆成带正负号的项，这里把项数限制在四个以内
                terms.add(new Term(kind.equals("sub"),b)); // 记录这项的值和正负号，减法对应负项
            else return false; // 返回假，表示这个条件不成立
            inputs.put(dest,b); // 记下各个输入值，按 dest 查找
            dependent.add(dest); // 把 dest 记入依赖当前值的项的集合
            prev=dest; // 把 dest 作为前一个值
        } // 对 line 的处理结束，继续看下一项
        if (wrap) return prev.equals(last); // 如果标记 wrap 为真，就返回 prev.equals(last)
        if (modulus==0 || !prev.equals(last)) return false; // 如果 modulus 为零或 prev 与 last 不同，就返回假
        Integer k=constant(multiplier); // 检查 multiplier 能否直接读成整数常量
        return k==null || (k>=0 && k<=Integer.MAX_VALUE/(modulus-1)); // 检查结果是否会超出整数范围
    } // match 处理完毕

    private String op(BasicBlock b,String rhs) { return ir.emit(b.lines,rhs); } // 将状态计算写入指定块

    String observe(BasicBlock anchor,BasicBlock cycle,BasicBlock verify, // 观测一轮更新并累计变换所需的量
                   Map<String,String> saved,Map<String,String> names) { // 用保存的初值和试跑时的新名字，比较周期前后的状态
        String a=renameValues(multiplier,names); // 按新旧名字对照表改写当前用到的名字
        String acc=ir.fresh(); // 分配一个新的 %p6opt 名字，避免和原有结果冲突
        if (modulus==0) { // 这里处理 modulus 为零的情况
            coefficient=op(cycle,"mul i32 "+acc+", "+a); // 让 acc 乘以 a
            cycle.lines.add(0,acc+" = phi i32 [ 1, %"+anchor.name+" ], [ "+coefficient+", %"+cycle.name+" ]"); // 为每条来边列出对应的值，运行时只取其中一个
            return "true"; // 返回真
        } // 上面的情况会直接返回，其余情况继续往下判断
        String b=op(cycle,"sub i32 "+names.get(numerator)+", "+names.get(product)); // 用左边的值减去右边的值，结果记作 b
        String legal=op(cycle,"icmp ule i32 "+a+", "+Integer.MAX_VALUE/(modulus-1)); // 按无符号数判断左边是否小于等于右边
        String top=op(cycle,"mul i32 "+a+", "+(modulus-1)); // 把两项相乘，结果记作 top
        String room=op(cycle,"sub i32 2147483647, "+top); // 用 2147483647 减去 top
        String fits=op(cycle,"icmp ule i32 "+b+", "+room); // 按无符号数判断 b 是否小于等于 room
        String safe=op(cycle,"and i1 "+legal+", "+fits); // 所有条件都成立才通过
        String prior=ir.fresh(); // 分配一个新的 %p6opt 名字，避免和原有结果冲突
        String valid=op(cycle,"and i1 "+prior+", "+safe); // 所有条件都成立才通过
        cycle.lines.add(0,prior+" = phi i1 [ true, %"+anchor.name+" ], [ "+valid+", %"+cycle.name+" ]"); // 在汇合处选出实际走过的路径传来的布尔值
        String wa=op(cycle,"zext i32 "+a+" to i64"); // 高位补零，把 a 从 i32 转为 i64
        String step=op(cycle,"mul i64 "+acc+", "+wa); // 让 acc 乘以 wa
        String reduced=op(cycle,"urem i64 "+step+", "+modulus); // 按无符号数取 step 除以 modulus 的余数
        cycle.lines.add(0,acc+" = phi i64 [ 1, %"+anchor.name+" ], [ "+reduced+", %"+cycle.name+" ]"); // 为每条来边列出对应的值，运行时只取其中一个
        coefficient=op(verify,"trunc i64 "+reduced+" to i32"); // 只保留低位，把 reduced 从 i64 转为 i32
        return guard(verify,saved.get(state),valid); // 检查初始值是否在允许的模数范围内
    } // observe 处理完毕

    String skip(BasicBlock from,BasicBlock power,BasicBlock tail,String times,String initial,String current) { // 把一个周期的变换重复应用多次
        String bias; // 准备求出每个周期里与初值无关的那部分增量
        if (modulus==0) { // 这里处理 modulus 为零的情况
            String term=op(from,"mul i32 "+initial+", "+coefficient); // 让 initial 乘以 coefficient
            bias=op(from,"sub i32 "+current+", "+term); // 用 current 减去 term
        } else { // 原计算带取余时，先把乘积按同一模数缩小再求差
            String x=op(from,"zext i32 "+initial+" to i64"); // 高位补零，把 initial 从 i32 转为 i64
            String a=op(from,"zext i32 "+coefficient+" to i64"); // 高位补零，把 coefficient 从 i32 转为 i64
            String ax=op(from,"mul i64 "+x+", "+a); // 让 x 乘以 a
            String reduced=op(from,"urem i64 "+ax+", "+modulus); // 按无符号数取 ax 除以 modulus 的余数
            String term=op(from,"trunc i64 "+reduced+" to i32"); // 只保留低位，把 reduced 从 i64 转为 i32
            String diff=op(from,"sub i32 "+current+", "+term); // 用 current 减去 term
            String negative=op(from,"icmp slt i32 "+diff+", 0"); // 判断 diff 是否小于 0
            String positive=op(from,"add i32 "+diff+", "+modulus); // 让 diff 加上 modulus
            bias=op(from,"select i1 "+negative+", i32 "+positive+", i32 "+diff); // negative 为真时取 positive，否则取 diff
        } // 这个分支到这里结束
        return ir.recurrences.repeatPeriodic(power,from,tail,times,current,coefficient,bias, // 将周期重复执行转交给仿射复合逻辑
                modulus==0?null:Integer.toString(modulus)); // 没有取余就传空值，有取余才把模数写入公式
    } // skip 处理完毕

    String guard(BasicBlock before,String initial,String enabled) { // 检查初始值是否在允许的模数范围内
        String small=op(before,"icmp ult i32 "+initial+", "+modulus); // 按无符号数判断 initial 是否小于 modulus
        return op(before,"and i1 "+enabled+", "+small); // 所有条件都成立才通过，返回结果名
    } // guard 处理完毕

    String probe(Map<String,BasicBlock> blocks,Loop l,BasicBlock cycle,BasicBlock done, // 生成探测代码，验证可用时转入周期计算
                 String fallback,Map<String,String> names,String more) { // 传入失败时的去向、改名表和是否继续试跑的判断结果
        String a=renameValues(multiplier,names); // 按新旧名字对照表改写当前用到的名字
        String ok=op(cycle,"icmp ule i32 "+a+", "+Integer.MAX_VALUE/(modulus-1)); // 按无符号数判断左边是否小于等于右边
        String wa=op(cycle,"zext i32 "+a+" to i64"); // 高位补零，把 a 从 i32 转为 i64
        String top=op(cycle,"mul i32 "+a+", "+(modulus-1)); // 把两项相乘，结果记作 top
        String room=op(cycle,"sub i32 2147483647, "+top); // 用 2147483647 减去 top
        String sum="0"; // 把累计和设为 0
        for (Term t:terms) { // 从参与计算的各项中逐个取出 t
            sum=op(cycle,(t.subtract?"sub":"add")+" i32 "+sum+", "+renameValues(t.operand,names)); // 换成这份副本的名字，再生成对应的指令
        } // 对 t 的处理结束，继续看下一项
        String fits=op(cycle,"icmp ule i32 "+sum+", "+room); // 按无符号数判断 sum 是否小于等于 room
        ok=op(cycle,"and i1 "+ok+", "+fits); // 所有条件都成立才通过
        String coefficient="1"; // 把 coefficient 设为 1
        if (!multiplier.equals("1")) { // 这里处理 multiplier 与 1 不同的情况
            String product=ir.fresh(); // 分配一个新的 %p6opt 名字，避免和原有结果冲突
            String wide=op(cycle,"mul i64 "+product+", "+wa); // 让 product 乘以 wa
            String step=op(cycle,"urem i64 "+wide+", "+modulus); // 按无符号数取 wide 除以 modulus 的余数
            cycle.lines.add(0,product+" = phi i64 [ 1, %"+l.before().name+" ], [ "+step+", %"+cycle.name+" ]"); // 把初次进入和回跳时的值合到一起
            coefficient=op(cycle,"trunc i64 "+step+" to i32"); // 只保留低位，把 step 从 i64 转为 i32
        } // 这个分支到这里结束
        String proceed=op(cycle,"and i1 "+more+", "+ok); // 所有条件都成立才通过
        BasicBlock check=new BasicBlock("p6verify"+ir.fresh().substring(6)); // 新建检查条件的基本块
        cycle.lines.add("br i1 "+proceed+", label %"+cycle.name+", label %"+check.name); // 条件为真就去 cycle，否则去 check
        check.lines.add("br i1 "+ok+", label %"+done.name+", label %"+fallback); // 按条件把控制流接到真、假两个目标
        blocks.put(check.name,check); // 把 check 按标签加入块表
        return coefficient; // 返回 coefficient，供调用者继续使用
    } // probe 处理完毕

    String apply(BasicBlock done,BasicBlock power,BasicBlock tail,String times, // 用已收集的变换计算更新后的状态
                 String initial,String a,String b) { // 从 initial 出发，重复应用一次乘 a 再加 b 的规则
        return ir.recurrences.repeatPeriodic(power,done,tail,times,initial,a,b,Integer.toString(modulus)); // 将周期重复执行转交给仿射复合逻辑
    } // apply 处理完毕
} // PeriodicMap 的定义到这里结束

final class PeriodicRuns { // 合并由周期条件区分的连续执行区段
    private final Optimizer ir; // 保存共享的优化器，生成临时名和调用其他优化时用它
    PeriodicRuns(Optimizer ir) { this.ir=ir; } // 接入共享的优化上下文
    private String op(BasicBlock b,String rhs) { return ir.emit(b.lines,rhs); } // 发出指令并返回临时结果
    private String rhs(String line) { return line.substring(line.indexOf(" = ")+3); } // 从赋值文本中取得等号右边的内容
    private String within(BasicBlock b,String x,int max) { // 用偏移和无符号比较检查对称范围
        String shifted=op(b,"add i32 "+x+", "+max); // 让 x 加上 max
        return op(b,"icmp ule i32 "+shifted+", "+(2L*max)); // 按无符号数判断左边是否小于等于右边，返回结果名
    } // within 处理完毕

    boolean run(Map<String,BasicBlock> blocks,BasicBlock head) { // 匹配循环头与条件块，构造分段执行路径
        if (head.predecessors.size()!=2 || head.lines.size()<3 || head.lines.size()>12) return false; // 如果循环头的前驱并非恰好 2 个或循环头的指令数少于 3 或循环头有超过 12 条指令，就放弃这次改写
        Matcher branch=COND.matcher(terminator(head)); // 尝试提取分支条件以及真、假两个去向
        if (!branch.matches()) return false; // 如果没有匹配到条件跳转，就放弃这次改写
        String cmp=head.lines.get(head.lines.size()-2); // 取倒数第二行，也就是末尾跳转之前的指令
        if (!cmp.startsWith(branch.group(1)+" = ")) return false; // 检查匹配到的操作数是否符合要求，满足条件时放弃这次改写
        Matcher guard=COMPARE.matcher(rhs(cmp)); // 尝试提取比较方式和左右两个操作数
        if (!guard.matches() || !guard.group(1).equals("slt")) return false; // 如果没有匹配到整数比较或比较方式与 “slt” 不同，就放弃这次改写
        String index=guard.group(2), bound=guard.group(3); // 从匹配结果中分别取出左操作数、右操作数
        BasicBlock test=blocks.get(branch.group(2)); // 找到条件成立时会进入的块
        if (test.predecessors.size()!=1 || test.lines.size()!=3) return false; // 判断块只能有一个前驱且恰好三条指令，否则放弃改写
        Matcher cond=COND.matcher(terminator(test)); // 尝试提取分支条件以及真、假两个去向
        if (!cond.matches() || !test.lines.get(1).startsWith(cond.group(1)+" = ")) return false; // 检查条件跳转的格式和操作数，有一项不合要求就放弃这次改写
        Matcher eq=COMPARE.matcher(rhs(test.lines.get(1))), rem=BINARY.matcher(rhs(test.lines.get(0))); // 分别匹配整数比较和整数二元运算
        if (!eq.matches() || !(eq.group(1).equals("eq") || eq.group(1).equals("ne")) // 检查整数比较、整数二元运算的格式和操作数
                || !rem.matches() || !rem.group(1).equals("srem") || !rem.group(2).equals(index) // 确认末尾确实在对目标表达式做有符号取余
                || !test.lines.get(0).startsWith(eq.group(2)+" = ")) return false; // 未满足 run 的要求，交回调用者处理
        String phase=eq.group(2); // 从匹配结果中取出左操作数
        Integer target=constant(eq.group(3)), period=constant(rem.group(3)); // 分别尝试把这几个操作数解析成常量，不能确定时保留 null
        if (target==null || target<0 || period==null || period<16 || target>=period) return false; // 检查周期长度是否合适，有一项不合要求就放弃这次改写
        BasicBlock idle=blocks.get(cond.group(eq.group(1).equals("eq")?3:2)); // 按跳转目标找对应的基本块
        if (idle.lines.size()!=1 || idle.predecessors.size()!=1 || !terminator(idle).startsWith("br label %")) return false; // 检查块的前驱和跳转关系，有一项不合要求就放弃这次改写
        BasicBlock latch=blocks.get(terminator(idle).substring(10)); // 按跳转目标找回跳块
        if (latch==head || latch.lines.size()>18 || !head.predecessors.contains(latch) // 检查块的前驱和跳转关系
                || !terminator(latch).equals("br label %"+head.name)) return false; // 未满足 run 的要求，交回调用者处理
        BasicBlock pre=head.predecessors.get(head.predecessors.get(0)==latch?1:0); // 取出对应的前驱，检查从哪里进入当前块
        Map<String,String> inactive=new LinkedHashMap<>(), scalar=new LinkedHashMap<>(); // 分别记录条件不成立时的值、标量路径对应的值
        for (String line:latch.lines.subList(0,latch.lines.size()-1)) { // 逐行检查计算部分，最后一条跳转单独处理
            int eqAt=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            if (eqAt<0) return false; // 如果这行没有定义新值，就放弃这次改写
            String dest=line.substring(0,eqAt); // 取等号左侧定义的结果名
            if (line.contains(" = phi i32 ")) { // 这里处理 line 中有 “= phi i32”的情况
                String from=edgeValue(line,idle.name); // 从 phi 中找出来自 idle 的标签的值
                if (from==null) return false; // from 还没确定时，放弃这次改写
                inactive.put(dest,from); // 记下条件不成立时的值，按 dest 查找
            } else scalar.put(dest,renameValues(rhs(line),inactive)); // 记下标量路径对应的值，按 dest 查找
        } // 对 line 的处理结束，继续看下一项
        String accumulator=null, update=null; // 先留出位置，寻找累积变量及其更新表达式
        List<String> keys=new ArrayList<>(); // 准备存放查询时要核对的键
        for (String line:head.lines.subList(0,head.lines.size()-2)) { // 逐行检查这一段指令
            if (!line.contains(" = phi i32 ")) return false; // 如果 line 中没有 “= phi i32”，就放弃这次改写
            String key=line.split(" = ")[0], value=edgeValue(line,latch.name); // 拿到 phi 的结果名和从循环尾传回来的值
            if (value==null || key.equals(bound)) return false; // 如果 value 还没确定或 key 与 bound 相同，就放弃这次改写
            value=inactive.getOrDefault(value,value); // 优先查条件不成立时的值，查不到就用 value
            keys.add(key); // 把 key 加入 keys
            if (key.equals(index)) { // 这里处理 key 与 index 相同的情况
                String seed=edgeValue(line,pre.name); // 从 phi 中找出来自前置块的标签的值
                if (seed==null || constant(seed)==null || constant(seed)<0 || !("add i32 "+index+", 1").equals(scalar.remove(value))) // 检查所需信息是否齐全，有一项不合要求就放弃这次改写
                    return false; // 未满足 run 的要求，交回调用者处理
            } else if (!value.equals(key)) { // 这里处理 value 与 key 不同的情况
                if (accumulator!=null) return false; // 如果 accumulator 已经有值，就放弃这次改写
                accumulator=key; // 把 key 作为当前的 accumulator
                update=value; // 把 value 作为更新值
            } // 这个分支到这里结束
        } // 对 line 的处理结束，继续看下一项
        if (!keys.contains(index)) return false; // 如果 keys 中没有 index，就放弃这次改写
        Integer modulus=null; // 暂时还没有找到模数
        if (update!=null) { // 这里处理 update 已经有值的情况
            Matcher reduce=BINARY.matcher(scalar.getOrDefault(update,"")); // 按整数二元运算的格式匹配，提取运算符和左右两项
            if (reduce.matches() && reduce.group(1).equals("srem")) { // 匹配到整数二元运算且操作是 srem 时进入这个分支
                modulus=constant(reduce.group(3)); // 试着取得常量模数，不能确定就返回 null
                if (modulus==null || modulus<=1) return false; // 如果 modulus 还没确定或 modulus 不超过 1，就放弃这次改写
                scalar.remove(update); // 从 scalar 去掉 update
                update=reduce.group(2); // 从匹配结果中取出左操作数
            } // 这个分支到这里结束
        } // 这个分支到这里结束
        Map<String,Integer> coefficients=new HashMap<>(); // 建表记录各项的系数
        Map<String,String> substitutions=new LinkedHashMap<>(); // 建表记录新旧值的替换关系
        if (accumulator!=null) { // 这里处理 accumulator 已经有值的情况
            coefficients.put(accumulator,1); // 记下各项的系数，按 accumulator 查找
            substitutions.put(accumulator,"0"); // 登记替换关系，后面用 0 代替 accumulator
        } // 这个分支到这里结束
        List<String> code=new ArrayList<>(); // 准备存放将要生成的指令
        Set<String> varying=new HashSet<>(List.of(index,phase)); // 拷贝当前内容，准备单独处理 varying
        for (String line:latch.lines) { // 逐行检查回跳块的指令
            int at=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            if (at>0 && !line.contains(" = phi ")) varying.add(line.substring(0,at)); // 若 at 大于 0 且 line 中没有 “= phi”，就收集随循环变化的值，留给后面统一处理
        } // 对 line 的处理结束，继续看下一项
        for (var entry:scalar.entrySet()) { // 逐项取出 scalar 里的键和对应的值
            Matcher operation=BINARY.matcher(entry.getValue()); // 按整数二元运算的格式匹配，提取运算符和左右两项
            if (!operation.matches() || !(operation.group(1).equals("add") || operation.group(1).equals("sub"))) return false; // 如果没有匹配到整数二元运算或不满足“操作是 add 或操作是 sub”，就放弃这次改写
            String a=operation.group(2), b=operation.group(3); // 从匹配结果中分别取出左操作数、右操作数
            if (varying.contains(a) || varying.contains(b)) return false; // 如果 varying 中有 a 或 varying 中有 b，就放弃这次改写
            int sign=operation.group(1).equals("add")?1:-1; // 操作是 add 时取 1，否则取 -1
            coefficients.put(entry.getKey(),coefficients.getOrDefault(a,0)+sign*coefficients.getOrDefault(b,0)); // 记下各项的系数，按 entry 的键查找
            String fresh=ir.emit(code,renameValues(entry.getValue(),substitutions)); // 换成这份副本的名字，再生成对应的指令
            substitutions.put(entry.getKey(),fresh); // 登记替换关系，后面用 fresh 代替 entry 的键
            varying.remove(entry.getKey()); // 从 varying 去掉 entry 的键
        } // 对 entry 的处理结束，继续看下一项
        if (accumulator!=null && (coefficients.getOrDefault(update,0)!=1 || !substitutions.containsKey(update))) return false; // 检查所需名字是否已经登记，满足条件时放弃这次改写
        String delta=update==null?null:substitutions.get(update); // 查找新旧值的替换关系，用 update 定位，条件不符就留空
        BasicBlock batch=new BasicBlock("p6run"+ir.fresh().substring(1)); // 新建处理一整组的基本块
        idle.lines.clear(); // 清空 idle 的指令，避免沿用上次的记录
        idle.lines.addAll(code); // 把将要生成的指令接到 idle 块
        String diff=op(idle,"sub i32 "+target+", "+phase); // 用 target 减去 phase
        String past=op(idle,"icmp slt i32 "+diff+", 0"); // 判断 diff 是否小于 0
        String wrapped=op(idle,"add i32 "+diff+", "+period); // 让 diff 加上 period
        String gap=op(idle,"select i1 "+past+", i32 "+wrapped+", i32 "+diff); // past 为真时取 wrapped，否则取 diff
        String left=op(idle,"sub i32 "+bound+", "+index); // 用 bound 减去 index
        String shorter=op(idle,"icmp slt i32 "+gap+", "+left); // 判断 gap 是否小于 left
        String n=op(idle,"select i1 "+shorter+", i32 "+gap+", i32 "+left); // shorter 为真时取 gap，否则取 left
        String take=op(idle,"icmp sgt i32 "+n+", 1"); // 判断 n 是否大于 1
        String answer=null; // 暂时还没有找到结果
        if (accumulator!=null && modulus!=null) { // 这里处理 accumulator 已经有值且 modulus 已经有值的情况
            String seedOK=within(idle,accumulator,modulus-1); // 用偏移和无符号比较检查对称范围
            String stepOK=within(idle,delta,Integer.MAX_VALUE-(modulus-1)); // 用偏移和无符号比较检查对称范围
            take=op(idle,"and i1 "+take+", "+seedOK); // 所有条件都成立才通过
            take=op(idle,"and i1 "+take+", "+stepOK); // 所有条件都成立才通过
            String d=op(batch,"sext i32 "+delta+" to i64"); // 保留符号，把 delta 从 i32 转为 i64
            String times=op(batch,"zext i32 "+n+" to i64"); // 高位补零，把 n 从 i32 转为 i64
            String total=op(batch,"mul i64 "+d+", "+times); // 让 d 乘以 times
            String base=op(batch,"sext i32 "+accumulator+" to i64"); // 保留符号，把 accumulator 从 i32 转为 i64
            String sum=op(batch,"add i64 "+base+", "+total); // 让 base 加上 total
            String residue=op(batch,"srem i64 "+sum+", "+modulus); // 取 sum 除以 modulus 的余数
            answer=op(batch,"trunc i64 "+residue+" to i32"); // 只保留低位，把 residue 从 i64 转为 i32
        } else if (accumulator!=null) { // 这里处理 accumulator 已经有值的情况
            String total=op(batch,"mul i32 "+n+", "+delta); // 让 n 乘以 delta
            answer=op(batch,"add i32 "+accumulator+", "+total); // 让 accumulator 加上 total
        } // 这个分支到这里结束
        idle.lines.add("br i1 "+take+", label %"+batch.name+", label %"+latch.name); // 条件为真就去 batch，否则去 latch
        String next=op(batch,"add i32 "+index+", "+n); // 让 index 加上 n
        batch.lines.add("br label %"+head.name); // 让当前块直接跳到 head
        for (int i=0;i<keys.size();i++) { // 用 i 逐项遍历查询时要核对的键
            String key=keys.get(i), value=key.equals(index)?next:key.equals(accumulator)?answer:key; // 按变量身份选择下一轮的下标、累积结果或其他回传值
            head.lines.set(i,head.lines.get(i)+", [ "+value+", %"+batch.name+" ]"); // 把改写后的内容放回循环头的指令的对应位置
        } // 本轮处理完，更新 i 再检查循环条件
        blocks.put(batch.name,batch); // 把 batch 按标签加入块表
        return true; // 告诉调用者这次尝试成功了
    } // run 处理完毕
} // PeriodicRuns 的定义到这里结束


final class PhaseBatch { // 按周期条件安排批量计算和逐步重算
    private final Optimizer ir; // 保存共享的优化器，生成临时名和调用其他优化时用它
    private final Loop l; // 保存准备按重复规律分段处理的循环
    private final Map<String,String> defs=new LinkedHashMap<>(); // 建表记录每个名字对应的定义
    private final Map<String,String> held=new HashMap<>(); // 建表记录需要保留的值
    private final Set<Integer> events=new TreeSet<>(); // 用集合记录可能触发的事件
    private record Test(int phase,boolean equality) {} // 记录判断的相位以及相等或不等关系
    private final Map<String,Test> tests=new HashMap<>(); // 建表记录要进行的判断
    private record Part(String value,int sign) {} // 表示参与求和的一项及其符号
    private record Sum(String name,int modulus,List<Part> terms,int slope,Part saw) {} // 记录累计量、模数、各项和周期性变化
    private final Map<String,Integer> periods=new HashMap<>(); // 建表记录重复周期
    private final List<Sum> sums=new ArrayList<>(); // 准备存放累加项
    private static final Pattern PICK=Pattern.compile("select i1 (%\\w+), i32 ([^,]+), i32 (\\S+)"); // 定义正则，后面用来识别条件选择
    private int period,first; // 记录经过多少轮开始重复，以及第一次执行的下标
    private String remainder; // 记住用来判断当前处于周期哪一步的余数
    private final Map<String,String> current=new LinkedHashMap<>(); // 建表记录当前有效的值
    private final List<String> code=new ArrayList<>(); // 准备存放将要生成的指令
    private String valid; // 保存运行时各项检查合在一起的判断结果
    private boolean combineFirst=true; // 把 combineFirst 标为真

    PhaseBatch(Optimizer ir,Loop loop) { this.ir=ir; l=loop; } // 保存当前循环和生成器，准备收集定义

    private boolean gather() { // 扫描条件、余数和累计状态，整理触发位置
        for (String line:l.instructions()) { // 按原顺序检查循环体里的每条计算指令
            int at=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            if (at<0 || line.contains("undef") || line.contains("poison")) return false; // 如果这行没有定义新值或 line 中有 “undef”或 line 中有 “poison”，就返回假
            String dst=line.substring(0,at),rhs=line.substring(at+3); // 分开本条指令的结果名和计算式，方便按名字继续追踪
            defs.put(dst,rhs); // 按结果名记住生成它的指令，方便稍后反查
            Matcher b=BINARY.matcher(rhs),c=COMPARE.matcher(rhs); // 分别匹配整数二元运算和整数比较
            if (b.matches()) { // 匹配到整数二元运算时进入这个分支
                Integer d=constant(b.group(3)); // 检查右操作数能否直接读成整数常量
                String op=b.group(1); // 从匹配结果中取出运算符
                if ((op.equals("sdiv") || op.equals("srem")) && (d==null || d==0 || d==-1)) return false; // 检查取余的输入和用途，满足条件时返回假
                if (op.equals("shl") && (d==null || d<0 || d>=32)) return false; // 检查所需信息是否齐全，满足条件时返回假
                if (op.equals("srem") && b.group(2).equals(l.index()) && d>=2) { // 这里处理操作是 srem 且左操作数与循环下标相同且 d 至少为 2 的情况
                    periods.put(dst,d); // 记下重复周期，按 dst 查找
                    if (remainder==null && d>=8) { // 这里处理 remainder 还没确定且 d 至少为 8 的情况
                        period=d; // 把 d 作为周期
                        remainder=dst; // 把 dst 作为余数
                    } // 这个分支到这里结束
                } // 这个分支到这里结束
            } else if (c.matches()) { // 匹配到整数比较，接着检查它的操作数
                if (!(c.group(1).equals("eq") || c.group(1).equals("ne")) || remainder==null) continue; // 检查所需信息是否齐全，有一项不合要求就跳到下一轮
                Integer k=c.group(2).equals(remainder)?constant(c.group(3)): // 如果余数在比较左边，就从右边取出待比较的常量
                        c.group(3).equals(remainder)?constant(c.group(2)):null; // 否则试试余数在右边的情况，两边都不是就无法识别
                if (k!=null && k>=0 && k<period) // 检查周期长度是否合适
                    tests.put(dst,new Test(k,c.group(1).equals("eq"))); // 记下要进行的判断，按 dst 查找
            } else if (!PICK.matcher(rhs).matches() && !rhs.startsWith("zext i1 ")) return false; // 如果没有匹配到条件选择且 rhs 不以“zext i1”开头，就返回假
        } // 对 line 的处理结束，继续看下一项
        if (tests.isEmpty() || (long)first+period>Integer.MAX_VALUE) return false; // 检查结果是否会超出整数范围，有一项不合要求就返回假
        for (String name:l.initial().keySet()) { // 逐个检查循环头里需要从上一轮传过来的值
            if (name.equals(l.index())) continue; // 如果 name 与循环下标相同，就跳过这一项
            String next=l.next().get(name); // 查找下一轮要接着用的值，对应 name
            Matcher pick=PICK.matcher(defs.getOrDefault(next,"")); // 尝试匹配条件选择
            if (!pick.matches()) continue; // 如果没有匹配到条件选择，就跳过这一项
            Test t=tests.get(pick.group(1)); // 查找要进行的判断
            if (t==null || !name.equals(pick.group(t.equality?3:2))) continue; // 如果 t 还没确定或 name 与 pick 匹配的内容不同，就跳过这一项
            held.put(next,name); // 记下需要保留的值，按 next 查找
            held.put(name,name); // 记下需要保留的值
            events.add((int)(((long)t.phase+period-first%period)%period)); // 收集可能触发的事件，留给后面统一处理
        } // 对 name 的处理结束，继续看下一项
        if (events.isEmpty() || events.size()>6 || events.size()*3>period // 检查周期长度是否合适
                || events.size()*defs.size()>240) return false; // 返回假，表示这个条件不成立
        for (String name:l.initial().keySet()) { // 逐个检查循环头里需要从上一轮传过来的值
            if (name.equals(l.index()) || held.containsKey(name)) continue; // 如果 name 与循环下标相同或 held 中有 name，就跳过这一项
            String value=l.next().get(name); // 查找下一轮要接着用的值，对应 name
            int modulus=0; // 把模数设为 0
            Matcher op=BINARY.matcher(defs.getOrDefault(value,"")); // 按整数二元运算的格式匹配，提取运算符和左右两项
            if (op.matches() && op.group(1).equals("srem")) { // 匹配到整数二元运算且操作是 srem 时进入这个分支
                modulus=constant(op.group(3)); // 试着取得常量模数，不能确定就返回 null
                if (modulus<2) return false; // 如果 modulus 小于 2，就返回假
                value=op.group(2); // 从匹配结果中取出左操作数
            } // 这个分支到这里结束
            List<Part> terms=new ArrayList<>(); // 准备存放参与计算的各项
            if (!linear(value,name,1,terms,0)) return false; // 如果 linear 的检查未通过，就返回假
            if (terms.stream().filter(t->t.value.equals(name)).mapToInt(Part::sign).sum()!=1) return false; // 旧累积量的系数合计必须是 1，才能直接叠加每轮变化
            terms.removeIf(t->t.value.equals(name)); // 按条件从 terms 中删去不再需要的项
            if (terms.isEmpty() || sums.size()==3) return false; // 如果 terms 为空或累加项的数量等于 3，就返回假
            int slope=terms.stream().filter(t->t.value.equals(l.index())).mapToInt(Part::sign).sum(); // 合并所有含下标的项，算出下标每加一会多贡献多少
            if (Math.abs((long)slope)*period>Integer.MAX_VALUE) return false; // 检查结果是否会超出整数范围，满足条件时返回假
            List<Part> saws=terms.stream().filter(t->periods.containsKey(t.value)).toList(); // 挑出随周期重复的项，例如下标对常量求余
            if (saws.size()>1 || (!saws.isEmpty() && slope!=0)) return false; // 如果 saws 的数量大于 1 或 saws 不为空且 slope 不为零，就返回假
            terms.removeAll(saws); // 从 terms 中去掉已经排除的那些项
            sums.add(new Sum(name,modulus,terms,slope,saws.isEmpty()?null:saws.get(0))); // 收集累加项，留给后面统一处理
        } // 对 name 的处理结束，继续看下一项
        return true; // 返回真，表示这个条件成立
    } // gather 处理完毕

    private boolean linear(String value,String name,int sign,List<Part> parts,int depth) { // 递归拆开加减项，记录每一项的符号
        if (depth>6 || parts.size()>7) return false; // 如果 depth 大于 6 或拆分出来的各项的数量大于 7，就返回假
        if (value.equals(name) || value.equals(l.index()) || periods.containsKey(value) || held.containsKey(value) // 检查周期长度是否合适
                || (!defs.containsKey(value) && !l.initial().containsKey(value) && !value.equals(l.condition()))) { // 既不在循环内定义也不是回传变量的值，按循环外的值处理
            if (value.equals(held.get(value))) combineFirst=false; // 若 value 与 held[value] 相同，就把 combineFirst 标为假
            parts.add(new Part(held.getOrDefault(value,value),sign)); // 收集拆分出来的各项，留给后面统一处理
            return true; // 返回真，表示这个条件成立
        } // 上面的情况会直接返回，其余情况继续往下判断
        Matcher op=BINARY.matcher(defs.getOrDefault(value,"")); // 按整数二元运算的格式匹配，提取运算符和左右两项
        if (!op.matches()) return false; // 如果没有匹配到整数二元运算，就返回假
        if (!(op.group(1).equals("add") || op.group(1).equals("sub"))) { // 这里处理不满足“操作是 add 或操作是 sub”的情况
            if (!stationary(value,depth)) return false; // 如果 stationary 的检查未通过，就返回假
            parts.add(new Part(value,sign)); // 收集拆分出来的各项，留给后面统一处理
            return true; // 返回真，表示这个条件成立
        } // 上面的情况会直接返回，其余情况继续往下判断
        return linear(op.group(2),name,sign,parts,depth+1) // 判断 linear 的检查通过且 linear 的检查通过
                && linear(op.group(3),name,op.group(1).equals("sub")?-sign:sign,parts,depth+1); // 减法的右项要翻转符号，加法的右项保持原符号
    } // linear 处理完毕

    private String op(String rhs) { return ir.emit(code,rhs); } // 在当前指令序列中生成一个结果值

    private boolean stationary(String x,int depth) { // 追踪依赖，判断一个值在区段内是否固定
        if (held.containsKey(x)) { // 这里处理 held 中有 x 的情况
            if (x.equals(held.get(x))) combineFirst=false; // 若 x 与 held[x] 相同，就把 combineFirst 标为假
            return true; // 返回真，表示这个条件成立
        } // 上面的情况会直接返回，其余情况继续往下判断
        if (l.initial().containsKey(x) || x.equals(l.condition()) || depth>5) return false; // 如果 l.initial() 中有 x 或 x 与 l 的循环条件相同或 depth 大于 5，就返回假
        if (!defs.containsKey(x)) return true; // 如果 defs 中没有 x，就返回真
        Matcher b=BINARY.matcher(defs.get(x)); // 按整数二元运算的格式匹配，提取运算符和左右两项
        return b.matches() && stationary(b.group(2),depth+1) && stationary(b.group(3),depth+1); // 检查整数二元运算的格式和操作数
    } // stationary 处理完毕

    private String evaluate(String x,Map<String,String> memo) { // 在当前相位代入已知值，计算表达式
        if (held.containsKey(x)) return current.get(held.get(x)); // 如果 held 中有 x，就返回 current[held.get(x)]
        if (memo.containsKey(x)) return memo.get(x); // 如果 memo 中有 x，就返回 memo[x]
        if (!defs.containsKey(x)) return current.getOrDefault(x,x); // 如果 defs 中没有 x，就提前返回
        Matcher b=BINARY.matcher(defs.get(x)); // 按整数二元运算的格式匹配，提取运算符和左右两项
        if (!b.matches()) throw new IllegalStateException("varying interval"); // 如果没有匹配到整数二元运算，就报告这里无法继续处理
        String a=evaluate(b.group(2),memo),c=evaluate(b.group(3),memo); // 分别求左右两项的值，已算过的部分从 memo 复用
        String value=op(b.group(1)+" i32 "+a+", "+c); // 按选定的运算生成一条 IR，把结果名存入 value
        memo.put(x,value); // 记下已经求过的结果，按 x 查找
        return value; // 返回当前值
    } // evaluate 处理完毕

    private String prefix(String u,int k) { // 由完整周期和余段算出余数序列的前缀和
        String a=op("zext i32 "+u+" to i64"); // 高位补零，把 u 从 i32 转为 i64
        String r=op("srem i32 "+u+", "+k); // 取 u 除以 k 的余数
        String b=op("zext i32 "+r+" to i64"); // 高位补零，把 r 从 i32 转为 i64
        String c=op("sub i64 "+k+", "+b); // 用 k 减去 b
        String whole=op("mul i64 "+a+", "+(k-1)); // 把两项相乘，结果记作 whole
        String tail=op("mul i64 "+b+", "+c); // 让 b 乘以 c
        String twice=op("sub i64 "+whole+", "+tail); // 用 whole 减去 tail
        return op("lshr i64 "+twice+", 1"); // 把 twice 右移 1 位，高位补零，返回结果名
    } // prefix 处理完毕

    private String offset(int pos) { // 生成相对于当前位置的偏移值
        String i=current.get(l.index()); // 查找当前有效的值，用循环下标定位
        return pos==0?i:op("add i32 "+i+", "+pos); // 根据条件决定是否让 i 加上 pos
    } // offset 处理完毕

    private String addSaw(String x,Part saw,int pos,int n,boolean wide) { // 把周期性变化的余数项加入区段总和
        if (saw==null) return x; // saw 还没确定时，返回 x
        int k=periods.get(saw.value); // 查找重复周期
        String effect; // 留出位置，记录这一段余数加起来是多少
        if (n==1) { // 这里处理 n 等于 1 的情况
            effect=op("srem i32 "+offset(pos)+", "+k); // 求有符号余数，结果记作 effect
        } else { // 连续多项时，用两次前缀和相减得到这段的和
            String lo=prefix(offset(pos),k),hi=prefix(offset(pos+n),k); // 分别算到起点之前和终点之前的余数总和
            effect=op("sub i64 "+hi+", "+lo); // 用 hi 减去 lo
            if (!wide) effect=op("trunc i64 "+effect+" to i32"); // 若标记 wide 为假，就截去高位，只保留目标类型容得下的低位
        } // 这个分支到这里结束
        return op((saw.sign>0?"add ":"sub ")+(wide?"i64 ":"i32 ")+x+", "+effect); // 把两项加起来，返回结果名
    } // addSaw 处理完毕

    private void check(String value,int bound) { // 累加运行时必须满足的范围条件
        String moved=op("add i32 "+value+", "+bound); // 让 value 加上 bound
        String ok=op("icmp ule i32 "+moved+", "+(int)(2L*bound)); // 按无符号数判断左边是否小于等于右边
        valid=valid==null?ok:op("and i1 "+valid+", "+ok); // 根据条件决定是否所有条件都成立才通过
    } // check 处理完毕

    private void idle(int pos,int n) { // 一次计算没有特殊事件的连续区段
        if (n==0) return; // 如果 n 为零，就提前返回
        Map<String,String> memo=new HashMap<>(); // 建表记录已经求过的结果
        for (Sum s:sums) { // 从累加项中逐个取出 s
            String x=current.get(s.name),delta="0"; // 取出这一段的起始值，本段增量先从零算起
            for (Part part:s.terms) // 从 s.terms 中逐个取出 part
                delta=op((part.sign>0?"add":"sub")+" i32 "+delta+", "+evaluate(part.value,memo)); // 让 delta 加上 evaluate
            if (pos!=0 && s.slope!=0) delta=op("add i32 "+delta+", "+(pos*s.slope)); // 若 pos 不为零且 s.slope 不为零，就把两项加起来，结果记作 delta
            int change=(n-1)*s.slope; // 用 n-1 乘以 s.slope
            long series=(long)n*change/2; // 用 (long)n*change 除以 2 取商
            String after; // 准备保存整段更新后的结果
            if (s.modulus==0 || n==1) { // 这里处理 s.modulus 为零或 n 等于 1 的情况
                if (n>1) delta=op("mul i32 "+delta+", "+n); // 若 n 大于 1，就让 delta 乘以 n
                if (series!=0) delta=op("add i32 "+delta+", "+(int)series); // 若 series 不为零，就把两项加起来，结果记作 delta
                delta=addSaw(delta,s.saw,pos,n,false); // 把周期性变化的余数项加入区段总和
                after=op("add i32 "+x+", "+delta); // 让 x 加上 delta
                if (s.modulus!=0) after=op("srem i32 "+after+", "+s.modulus); // 若 s.modulus 不为零，就求有符号余数，结果记作 after
            } else { // 多次更新还涉及取余时，先检查合并计算的取值范围
                int room=Integer.MAX_VALUE-(s.modulus-1); // 用整数上限减去 s.modulus-1
                long reciprocal=Long.divideUnsigned(-1L,s.modulus)+1; // 把倒数按 2 的 64 次方放大并向上取整，供乘法求余使用
                long error=reciprocal*s.modulus; // 用 reciprocal 乘以 s.modulus
                long limit=error==0?0:(Long.MAX_VALUE/error-(s.modulus-1))/n; // 按“error 为零”的判断结果选择循环边界的取值
                boolean direct=limit>=Math.min(room,262144); // 看误差允许的范围是否足够大，决定是否采用乘法求余
                int bound=direct?(int)Math.min(room,limit):room; // 按“标记 direct 为真”的判断结果选择边界的取值
                check(delta,bound); // 累加运行时必须满足的范围条件
                if (s.saw!=null) change=s.saw.sign*(periods.get(s.saw.value)-1); // s.saw 已经有值时更新 change
                if (change!=0) { // 这里处理 change 不为零的情况
                    String last=op("add i32 "+delta+", "+change); // 让 delta 加上 change
                    check(last,bound); // 累加运行时必须满足的范围条件
                    String diff=op("xor i32 "+delta+", "+last); // 找出 delta 和 last 不同的位
                    String monotone=op("icmp sge i32 "+diff+", 0"); // 判断 diff 是否大于等于 0
                    valid=op("and i1 "+valid+", "+monotone); // 所有条件都成立才通过
                } // 这个分支到这里结束
                String a=op("sext i32 "+x+" to i64"); // 保留符号，把 x 从 i32 转为 i64
                String b=op("sext i32 "+delta+" to i64"); // 保留符号，把 delta 从 i32 转为 i64
                String net=op("mul i64 "+b+", "+n); // 让 b 乘以 n
                if (series!=0) net=op("add i64 "+net+", "+series); // 若 series 不为零，就让 net 加上 series
                net=addSaw(net,s.saw,pos,n,true); // 把周期性变化的余数项加入区段总和
                String total=op("add i64 "+a+", "+net); // 让 a 加上 net
                if (direct) { // 这里处理标记 direct 为真的情况
                    String low=op("mul i64 "+total+", "+reciprocal); // 让 total 乘以 reciprocal
                    String frac=op("zext i64 "+low+" to i128"); // 高位补零，把 low 从 i64 转为 i128
                    String wide=op("mul i128 "+frac+", "+s.modulus); // 计算 frac 乘 s.modulus，结果记作 wide
                    String high=op("lshr i128 "+wide+", 64"); // 把 wide 右移 64 位，高位补零
                    String rem=op("trunc i128 "+high+" to i32"); // 只保留低位，把 high 从 i128 转为 i32
                    String neg=op("icmp slt i64 "+total+", 0"); // 判断 total 是否小于 0
                    String bias=op("select i1 "+neg+", i32 "+(1-s.modulus)+", i32 0"); // 用 select 根据条件取值，结果记作 bias
                    after=op("add i32 "+rem+", "+bias); // 让 rem 加上 bias
                } else { // 范围不适合用倒数时，直接按 64 位有符号数求余
                    String r=op("srem i64 "+total+", "+s.modulus); // 求有符号余数，结果记作 r
                    after=op("trunc i64 "+r+" to i32"); // 只保留低位，把 r 从 i64 转为 i32
                } // 另一种情况也处理完毕
            } // 这个分支到这里结束
            current.put(s.name,after); // 把 s 的标签对应的值更新为 after
        } // 对 s 的处理结束，继续看下一项
    } // idle 处理完毕

    private void event(int offset) { // 按原更新规则处理一次条件触发
        int phase=(int)(((long)first+offset)%period); // 用当前值除以 period 取余数
        Map<String,String> rename=new HashMap<>(current); // 复制当前有效的值，后面的修改只影响这份副本
        if (offset!=0) rename.put(l.index(),op("add i32 "+current.get(l.index())+", "+offset)); // 若 offset 不为零，就记住原名字对应的新值，改写后续引用时直接查表
        rename.put(l.condition(),"true"); // 登记替换关系，后面用真代替 l 的循环条件
        for (var e:defs.entrySet()) { // 逐项取出 defs 里的键和对应的值
            String key=e.getKey(); // 取出当前表项的键，定位对应的查找键
            if (key.equals(remainder)) rename.put(key,Integer.toString(phase)); // 若 key 与 remainder 相同，就记住原名字对应的新值，改写后续引用时直接查表
            else if (tests.containsKey(key)) { // 这里处理 tests 中有 key 的情况
                Test t=tests.get(key); // 查找要进行的判断，用 key 定位
                rename.put(key,Boolean.toString((phase==t.phase)==t.equality)); // 记住原名字对应的新值，改写后续引用时直接查表
            } else { // 其他表达式继续检查能不能利用已经确定的判断结果
                Matcher m=PICK.matcher(e.getValue()); // 尝试匹配条件选择
                if (m.matches() && tests.containsKey(m.group(1))) { // 匹配到条件选择且 tests 中有 m 匹配出的第 1 项时进入这个分支
                    String value=m.group("true".equals(rename.get(m.group(1)))?2:3); // 从匹配结果中取出 m 匹配的内容
                    rename.put(key,rename.getOrDefault(value,value)); // 记住原名字对应的新值，改写后续引用时直接查表
                } else rename.put(key,op(renameValues(e.getValue(),rename))); // 记住原名字对应的新值，改写后续引用时直接查表
            } // 这个分支到这里结束
        } // 对 e 的处理结束，继续看下一项
        for (String name:l.initial().keySet()) if (!name.equals(l.index())) { // 逐个检查循环头里需要从上一轮传过来的值
            if (combineFirst && !held.containsKey(name)) continue; // 如果标记 combineFirst 为真且 held 中没有 name，就跳过这一项
            String next=l.next().get(name); // 查找下一轮要接着用的值，对应 name
            current.put(name,rename.getOrDefault(next,next)); // 把这次算出的值记到 current，后面用同一名字就能取到
        } // 这个分支到这里结束
    } // event 处理完毕

    boolean emit(Map<String,BasicBlock> blocks,BasicBlock fallback) { // 安排完整批次的入口、更新、检查和退出
        Integer start=constant(l.start()),end=constant(l.limit()); // 分别尝试把这几个操作数解析成常量，不能确定时保留 null
        if (start==null || start<0 || l.initial().size()<2 || l.initial().size()>8 // 检查循环体长度和处理成本
                || l.initial().containsValue("undef") || l.limit().equals("undef") || l.instructions().size()>60) // 初值或停止位置未定义时，无法推断完整周期的次数
            return false; // 未满足 emit 的要求，交回调用者处理
        first=start; // 把 start 作为首项
        if (!gather() || (end!=null && end<first+period)) return false; // 检查周期长度是否合适，有一项不合要求就放弃这次改写
        BasicBlock group=new BasicBlock("p6events"+ir.fresh().substring(6)); // 新建保存 group 路径指令的基本块
        for (String k:l.initial().keySet()) current.put(k,ir.fresh()); // 逐个检查循环头里需要从上一轮传过来的值，把 k 对应的值更新为新的临时名
        Map<String,String> before=new LinkedHashMap<>(current); // 复制当前有效的值，后面的修改只影响这份副本
        int pos=0; // 把位置设为 0
        for (int k:events) { // 从可能触发的事件中逐个取出 k
            idle(pos,k-pos); // 一次计算没有特殊事件的连续区段
            event(k); // 按原更新规则处理一次条件触发
            pos=combineFirst?k:k+1; // 标记 combineFirst 为真时取 k，否则取 k+1
        } // 对 k 的处理结束，继续看下一项
        idle(pos,period-pos); // 一次计算没有特殊事件的连续区段
        String next=op("add i32 "+before.get(l.index())+", "+period); // 把两项加起来，结果记作 next
        current.put(l.index(),next); // 把循环下标对应的值更新为 next
        List<String> pre=l.before().lines; // 取出前置块中待处理的指令列表
        pre.remove(pre.size()-1); // 从 pre 去掉 pre.size()-1
        String go=ir.emit(pre,"icmp sge i32 "+l.limit()+", "+(first+period)); // 判断左边是否大于等于右边
        for (Sum s:sums) if (s.modulus!=0) { // 从累加项中逐个取出 s
            int bound=s.modulus-1; // 用 s.modulus 减去 1，算出边界
            String x=ir.emit(pre,"add i32 "+l.initial().get(s.name)+", "+bound); // 把两项加起来，结果记作 x
            String ok=ir.emit(pre,"icmp ule i32 "+x+", "+(int)(2L*bound)); // 按无符号数判断左边是否小于等于右边
            go=ir.emit(pre,"and i1 "+go+", "+ok); // 所有条件都成立才通过
        } // 这个分支到这里结束
        String last=ir.emit(pre,"sub i32 "+l.limit()+", "+period); // 计算循环边界减 period，结果记作 last
        pre.add("br i1 "+go+", label %"+group.name+", label %"+fallback.name); // 条件为真就去 group，否则去 fallback
        if (valid!=null && sums.stream().anyMatch(s->(s.slope!=0 || s.saw!=null) && s.modulus!=0)) { // 检查模数和中间结果的范围
            replay(blocks,group,before,next,last,fallback); // 快速路径检查失败时，重算该批并汇合
            return true; // 告诉调用者这次尝试成功了
        } // 上面的情况会直接返回，其余情况继续往下判断
        int j=0; // 把 j 设为 0
        for (String k:l.initial().keySet()) { // 逐个检查循环头里需要从上一轮传过来的值
            String old=before.get(k),value=current.get(k); // 取同一变量在这段执行之前和之后的值
            group.lines.add(old+" = phi i32 [ "+l.initial().get(k)+", %"+l.before().name+" ], [ "+value+", %"+group.name+" ]"); // 把初次进入和回跳时的值合到一起
            if (valid!=null) value=op("select i1 "+valid+", i32 "+value+", i32 "+old); // 若 valid 已经有值，就 valid 为真时取 value，否则取 old
            fallback.lines.set(j,fallback.lines.get(j)+", [ "+value+", %"+group.name+" ]"); // 把改写后的内容放回回退路径的指令的对应位置
            j++; // 把 j 加一
        } // 对 k 的处理结束，继续看下一项
        String more=op("icmp sle i32 "+next+", "+last); // 判断 next 是否小于等于 last
        if (valid!=null) more=op("and i1 "+valid+", "+more); // 若 valid 已经有值，就所有条件都成立才通过
        group.lines.addAll(code); // 把将要生成的指令接到 group 块
        group.lines.add("br i1 "+more+", label %"+group.name+", label %"+fallback.name); // 条件为真就去 group，否则去 fallback
        blocks.put(group.name,group); // 把 group 按标签加入块表
        return true; // 告诉调用者这次尝试成功了
    } // emit 处理完毕

    private void replay(Map<String,BasicBlock> blocks,BasicBlock group,Map<String,String> before, // 快速路径检查失败时，重算该批并汇合
                        String end,String last,BasicBlock fallback) { // 传入整段终点、末项和不能整段处理时要回去的块
        String id=group.name.substring(8); // 截出后面要使用的操作数
        BasicBlock scalar=new BasicBlock("p6phaseagain"+id), join=new BasicBlock("p6joinphase"+id); // 为不同的执行路径分别创建基本块
        Map<String,String> step=new HashMap<>(); // 用 step 按名字快速查找对应值
        step.put(l.condition(),"true"); // 把 l 的循环条件对应的值更新为真
        for (String k:before.keySet()) step.put(k,ir.fresh()); // 依次检查更新前的值中登记的名字，把 k 对应的值更新为新的临时名
        for (String k:defs.keySet()) step.put(k,ir.fresh()); // 依次检查每个名字对应的定义中登记的名字，把 k 对应的值更新为新的临时名
        int row=0; // 把行号设为 0
        for (String k:before.keySet()) { // 依次检查更新前的值中登记的名字
            String after=k.equals(l.index())?end:ir.fresh(); // k 与循环下标相同时取 end，否则取新的临时名
            String orig=l.next().get(k),slow=step.getOrDefault(orig,orig); // 查出原来回传的值，再找到逐项执行时对应的新名
            group.lines.add(before.get(k)+" = phi i32 [ "+l.initial().get(k)+", %"+l.before().name+ // 把初次进入和回跳时的值合到一起
                    " ], [ "+after+", %"+join.name+" ]"); // 从汇合块回来时，接收整个分组处理后的结果
            scalar.lines.add(step.get(k)+" = phi i32 [ "+before.get(k)+", %"+group.name+ // 把初次进入和回跳时的值合到一起
                    " ], [ "+slow+", %"+scalar.name+" ]"); // 逐项执行时，下一次继续使用上一次的更新值
            if (!k.equals(l.index())) // k 与循环下标不同时，为每条来边列出对应的值，运行时只取其中一个
                join.lines.add(after+" = phi i32 [ "+current.get(k)+", %"+group.name+ // 为每条来边列出对应的值，运行时只取其中一个
                        " ], [ "+slow+", %"+scalar.name+" ]"); // 从逐项路径到达时，合流处接收最后一次的结果
            fallback.lines.set(row,fallback.lines.get(row)+", [ "+after+", %"+join.name+" ]"); // 把改写后的内容放回回退路径的指令的对应位置
            row++; // 把行号加一
        } // 对 k 的处理结束，继续看下一项
        group.lines.addAll(code); // 把将要生成的指令接到 group 块
        group.lines.add("br i1 "+valid+", label %"+join.name+", label %"+scalar.name); // 条件为真就去 join，否则去 scalar
        for (var e:defs.entrySet()) // 逐项取出 defs 里的键和对应的值
            scalar.lines.add(step.get(e.getKey())+" = "+renameValues(e.getValue(),step)); // 复制这条指令，同时换成当前路径的新名字
        String again=ir.emit(scalar.lines,"icmp ne i32 "+step.get(l.next().get(l.index()))+", "+end); // 检查两边是否不同
        scalar.lines.add("br i1 "+again+", label %"+scalar.name+", label %"+join.name); // 条件为真就去 scalar，否则去 join
        String more=ir.emit(join.lines,"icmp sle i32 "+end+", "+last); // 判断 end 是否小于等于 last
        join.lines.add("br i1 "+more+", label %"+group.name+", label %"+fallback.name); // 条件为真就去 group，否则去 fallback
        for (BasicBlock b:List.of(group,scalar,join)) blocks.put(b.name,b); // 逐个处理这几个新块，按名字登记到块表，把 b 按标签加入块表
    } // replay 处理完毕
} // PhaseBatch 的定义到这里结束
