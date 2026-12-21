package impl; // 和其他优化类放在同一个包，方便共享类和方法

import java.util.*; // 引入存指令、查名字和去重用的集合
import java.util.regex.*; // 用正则从 IR 文本中提取操作数和标签
import static impl.IR.*; // 直接使用 IR 里的类型、指令匹配规则和图操作


final class Recurrences { // 把前后几次更新合成一次，例如两次 2*x+3 等于一次 4*x+9
    private final Optimizer ir; // 保存共享的优化器，生成临时名和调用其他优化时用它
    Recurrences(Optimizer ir) { this.ir = ir; } // 保存分析、向量化和生成指令所需的上下文

    private String emitForm(List<String> out, ModularRecurrence.Plan plan, // 按计划中的系数生成一次取模线性组合
                            Map<String,String> current, long[] coefficients,String index) { // current 存放本轮用的值，coefficients 列出每个变量要乘几，index 是下标
        int count=plan.symbols().size(), mod=plan.modulus(); // 取出参与计算的变量个数和最终要用的模数
        long room=Long.MAX_VALUE/mod-coefficients[count]; // 先给常数项留出空间，再看还能容纳多少变量贡献
        for (int i=0;i<count && room>=0;i++) // 循环变量 i 从 0 开始，i 小于 count 且 room 至少为 0 时继续
            room-=coefficients[i]*(plan.symbols().get(i).equals(index)?plan.limit()-1L:mod-1L); // 扣减 room
        if (room>=0 && (mod&(mod-1))!=0) { // 这里处理 room 至少为 0 且 mod&(mod-1) 不为零的情况
            long m=Long.divideUnsigned(-1L,mod)+1; // 用整数表示放大后的倒数，后面用乘法计算余数
            String low=Long.toString(coefficients[count]*m); // 把 Long 转成文本，方便拼到 IR 里
            for (int i=0;i<count;i++) { // 循环变量 i 从 0 开始，i 小于 count 时继续
                if (coefficients[i]==0) continue; // 如果 coefficients[i] 为零，就跳过这一项
                String key=plan.symbols().get(i); // 从 plan.symbols() 中查 i 对应的值
                String input=ir.emit(out,"zext i32 "+current.getOrDefault(key,key)+" to i64"); // 高位补零，将值扩到更宽的类型
                String term=ir.emit(out,"mul i64 "+input+", "+(coefficients[i]*m)); // 把两项相乘，结果记作 term
                low=low.equals("0")?term:ir.emit(out,"add i64 "+low+", "+term); // 根据条件决定是否让 low 加上 term
            } // 本轮处理完，更新 i 再检查循环条件
            String fraction=ir.emit(out,"zext i64 "+low+" to i128"); // 高位补零，把 low 从 i64 转为 i128
            String product=ir.emit(out,"mul i128 "+fraction+", "+mod); // 让 fraction 乘以 mod
            String high=ir.emit(out,"lshr i128 "+product+", 64"); // 把 product 右移 64 位，高位补零
            return ir.emit(out,"trunc i128 "+high+" to i32"); // 只保留低位，把 high 从 i128 转为 i32
        } // 上面的情况会直接返回，其余情况继续往下判断
        String sum=Long.toString(coefficients[count]); // 把 Long 转成文本，方便拼到 IR 里
        long bound=coefficients[count]; // 从最后一项开始算上界，因为这一项是固定常数
        for (int i=0;i<count;i++) { // 循环变量 i 从 0 开始，i 小于 count 时继续
            long k=coefficients[i]; // 读出第 i 个变量在这个结果中的系数
            if (k==0) continue; // 如果 k 为零，就跳过这一项
            String symbol=plan.symbols().get(i); // 从 plan.symbols() 中查 i 对应的值
            String value=current.getOrDefault(symbol,symbol); // 优先查当前有效的值，查不到就用 symbol
            String term=ir.emit(out,"zext i32 "+value+" to i64"); // 高位补零，把 value 从 i32 转为 i64
            if (k!=1) term=ir.emit(out,"mul i64 "+term+", "+k); // 若 k 不等于 1，就让 term 乘以 k
            long upper=k*Integer.MAX_VALUE; // 用 k 乘以整数上限，算出上界
            if (bound>Long.MAX_VALUE-upper) { // 这里处理 bound 大于 long 上限-upper 的情况
                sum=ir.emit(out,"urem i64 "+sum+", "+mod); // 按无符号数取 sum 除以 mod 的余数
                bound=mod-1; // 用 mod 减去 1，算出边界
            } // 这个分支到这里结束
            sum=sum.equals("0") ? term : ir.emit(out,"add i64 "+sum+", "+term); // 根据条件决定是否让 sum 加上 term
            bound+=upper; // 累加到 bound
        } // 本轮处理完，更新 i 再检查循环条件
        if (bound>=mod) sum=ir.emit(out,"urem i64 "+sum+", "+mod); // 若 bound 至少为 mod，就按无符号数取 sum 除以 mod 的余数
        return ir.emit(out,"trunc i64 "+sum+" to i32"); // 只保留低位，把 sum 从 i64 转为 i32
    } // emitForm 处理完毕

    private record Affine(long scale, long offset) {} // 记录一次仿射更新的倍率和偏移
    private record StreamUpdate(String state, Affine affine, long modulus) {} // 描述独立状态的更新规则及模数

    int permutationSize(Loop l,String state) { // 根据系数与模数的公因数判断置换规模
        StreamUpdate rule=independentUpdate(l,state); // 分离只依赖自身状态的仿射更新式
        if (rule==null) return 0; // rule 还没确定时，返回零
        long a=rule.affine.scale,b=rule.modulus; // 取出旧值要乘的倍数和最后取余用的模数
        while (b!=0) { long r=a%b; a=b; b=r; } // 只要 b 不为零就继续下一步
        return a==1?(int)rule.modulus:0; // a 等于 1 时取 rule.modulus，否则取 0
    } // permutationSize 处理完毕

    private StreamUpdate independentUpdate(Loop l,String requested) { // 分离只依赖自身状态的仿射更新式
        for (String name:l.initial().keySet()) { // 逐个检查循环头里需要从上一轮传过来的值
            if (name.equals(l.index()) || (requested!=null && !name.equals(requested))) continue; // 检查表达式与循环下标的关系，有一项不合要求就跳到下一轮
            String seed=l.initial().get(name); // 查找从循环外第一次进入时带来的值
            if (seed.equals("undef")) continue; // 如果 seed 与 “undef” 相同，就跳过这一项
            Map<String,Affine> values=new LinkedHashMap<>(); // 建表记录当前可用的值
            values.put(name,new Affine(1,0)); // 把 name 对应的值更新为 new Affine(1,0)
            for (String line:l.instructions()) { // 按原顺序检查循环体里的每条计算指令
                int at=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
                if (at<0) continue; // 没有等号就没有新的定义，继续看下一条
                Matcher op=BINARY.matcher(line.substring(at+3)); // 按整数二元运算的格式匹配，提取运算符和左右两项
                if (!op.matches()) continue; // 如果没有匹配到整数二元运算，就跳过这一项
                String dst=line.substring(0,at); // 取等号左侧定义的结果名
                Affine a=values.get(op.group(2)); // 按名字查找当前这一步可以使用的值
                Integer k=constant(op.group(3)); // 检查右操作数能否直接读成整数常量
                if (a==null && (op.group(1).equals("add") || op.group(1).equals("mul"))) { // 这里处理 a 还没确定且操作是 add 或操作是 mul 的情况
                    a=values.get(op.group(3)); // 按名字查找当前这一步可以使用的值
                    k=constant(op.group(2)); // 检查左操作数能否直接读成整数常量
                } // 这个分支到这里结束
                if (k==null || k<0 || a==null) continue; // 如果 k 还没确定或 k 小于 0 或 a 还没确定时，跳过这一项
                if (dst.equals(l.next().get(name)) && op.group(1).equals("srem") && k>1 // 检查结果是否会超出整数范围
                        && (requested!=null || (k & (k-1))!=0) && k<=(Long.MAX_VALUE/k)/k && a.scale>0 // 通常跳过 2 的幂，并要求系数为正且 k 的三次方能放进 long
                        && a.scale*(k-1L)+a.offset<=Integer.MAX_VALUE) { // 旧值最大按 k 减一估算，确保乘完再加仍不会超出 i32
                    Integer initial=constant(seed); // 检查 seed 能否直接读成整数常量
                    if (initial==null || (initial>=0 && initial<k)) return new StreamUpdate(name,a,k); // 检查所需信息是否齐全，有一项不合要求就提前返回
                } // 这个分支到这里结束
                Affine update=switch(op.group(1)) { // 根据运算符选择更新值的计算方式
                    case "add" -> new Affine(a.scale,a.offset+k); // 加上常数 k，只有固定偏移会变
                    case "mul" -> k==0 ? null : new Affine(a.scale*k,a.offset*k); // 乘以 k 时系数和偏移一起乘，乘零单独放弃
                    case "shl" -> k>30 ? null : new Affine(a.scale<<k,a.offset<<k); // 左移相当于同时放大两项，这里最多允许移 30 位
                    default -> null; // 其他运算推不出这种一次式
                }; // 结束按不同情况选择处理方式
                if (update!=null && update.scale<=Integer.MAX_VALUE && update.offset<=Integer.MAX_VALUE) // 检查结果是否会超出整数范围
                    values.put(dst,update); // 把 dst 对应的值更新为 update
            } // 对 line 的处理结束，继续看下一项
        } // 对 name 的处理结束，继续看下一项
        return null; // 没有找到合适的结果，交给调用者尝试其他办法
    } // independentUpdate 处理完毕

    private record Weight(String a,String b,String c) {} // 记录状态项、下标项和常量项的系数
    private record RuntimeWeights(String wide,List<Weight> lanes) {} // 保存扩展位宽的除数及各通道权重

    private RuntimeWeights runtimeWeights(IndexedRecurrence plan,List<String> setup) { // 在运行时计算模数相关的各通道系数
        String d=ir.emit(setup,"zext i32 "+plan.variable()+" to i64"); // 高位补零，将值扩到更宽的类型
        String top=ir.emit(setup,"udiv i64 -1, "+d); // 按无符号数求 -1 除以 d 的商
        String m=ir.emit(setup,"add i64 "+top+", 1"); // 让 top 加上 1
        String wide=ir.emit(setup,"zext i64 "+d+" to i128"); // 高位补零，把 d 从 i64 转为 i128
        List<Weight> weights=new ArrayList<>(); // 准备存放每一项的权重
        String a="1", b="0", c="0"; // 起初只保留原值一次，下标和常数两项的贡献都是零
        for (int j=0;j<plan.width();j++) { // 循环变量 j 从 0 开始，j 小于 plan.width() 时继续
            a=weightStep(setup,a,plan.a(),0,d); // 更新一个系数并按给定除数取余
            b=weightStep(setup,b,plan.a(),plan.b(),d); // 更新一个系数并按给定除数取余
            c=weightStep(setup,c,plan.a(),plan.c()+j*plan.b(),d); // 更新一个系数并按给定除数取余
            weights.add(new Weight(ir.emit(setup,"mul i64 "+a+", "+m), // 计算 a 乘 m
                    b.equals("0")?null:ir.emit(setup,"mul i64 "+b+", "+m), // 让 b 乘以 m
                    c.equals("0")?null:ir.emit(setup,"mul i64 "+c+", "+m))); // 让 c 乘以 m
        } // 本轮处理完，更新 j 再检查循环条件
        return new RuntimeWeights(wide,weights); // 把各项信息合成 RuntimeWeights 返回
    } // runtimeWeights 处理完毕

    private String weightStep(List<String> setup,String value,long scale,long bias,String divisor) { // 更新一个系数并按给定除数取余
        if (value.equals("0") && bias==0) return "0"; // 如果 value 与 0 相同且 bias 为零，就返回 0
        String product=ir.emit(setup,"mul i64 "+value+", "+scale); // 让 value 乘以 scale
        if (bias!=0) product=ir.emit(setup,"add i64 "+product+", "+bias); // 若 bias 不为零，就让 product 加上 bias
        return ir.emit(setup,"urem i64 "+product+", "+divisor); // 按无符号数取 product 除以 divisor 的余数，返回结果名
    } // weightStep 处理完毕

    private Map<String,String> indexedLanes(Loop l,IndexedRecurrence plan,List<String> lines, // 为各步组合输入状态、循环下标和常量项
                                           Map<String,String> start,String phase,int count,Map<String,Span> bounds, // 从 start 这组值和当前周期位置开始，生成 count 轮计算
                                           RuntimeWeights weights) { // 如果系数要到运行时才知道，就从 weights 里取
        String result=l.next().get(plan.state()); // 查找下一轮要接着用的值，对应 plan.state()
        long d=plan.modulus(), m=Long.divideUnsigned(-1L,d)+1; // 取出除数 d，再准备乘法求余用的放大倒数
        long a=1,b=0,c=0; // 初始公式是原值乘 1，下标乘 0，再加 0
        String x=ir.emit(lines,"zext i32 "+start.get(plan.state())+" to i64"); // 高位补零，将值扩到更宽的类型
        Integer fixed=constant(phase); // 检查 phase 能否直接读成整数常量
        String f=fixed==null?ir.emit(lines,"zext i32 "+phase+" to i64"):phase; // 根据条件决定是否高位补零，将值扩到更宽的类型
        Map<String,String> current=start; // 把 start 作为当前值
        for (int j=0;j<count;j++) { // 循环变量 j 从 0 开始，j 小于 count 时继续
            a=a*plan.a()%d; // 用 a*plan.a() 除以 d 取余数
            b=(b*plan.a()+plan.b())%d; // 用当前值除以 d 取余数
            c=(c*plan.a()+plan.b()*j+plan.c())%d; // 用当前值除以 d 取余数
            Map<String,String> names=new LinkedHashMap<>(current); // 复制当前有效的值，后面的修改只影响这份副本
            names.put(l.condition(),"true"); // 登记替换关系，后面用真代替 l 的循环条件
            for (String line:l.instructions()) { // 按原顺序检查循环体里的每条计算指令
                int eq=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
                String dst=eq<0?"":line.substring(0,eq); // 按“这行没有定义新值”的判断结果选择目标的取值
                if (eq>=0) names.put(dst,ir.fresh()); // 若这行定义了新值，就为这份副本中的结果分配新名字，避免和原定义冲突
                if (dst.equals(result)) { // 这里处理 dst 与 result 相同的情况
                    long constant=fixed==null?c:(c+b*fixed)%d; // fixed 还没确定时取 c，否则取 (c+b*fixed)%d
                    Weight w=weights==null?new Weight(Long.toString(a*m), // 按“weights 还没确定”的判断结果选择 w 的取值
                            b!=0 && fixed==null?Long.toString(b*m):null,constant==0?null:Long.toString(constant*m)) // 只保留还没合并掉的下标项和非零常数项
                            :weights.lanes.get(j); // 已经备好运行时系数就直接取第 j 份
                    String low=ir.emit(lines,"mul i64 "+x+", "+w.a); // 计算 x 乘 w.a，结果记作 low
                    if (w.b!=null) { // 这里处理 w.b 已经有值的情况
                        String term=ir.emit(lines,"mul i64 "+f+", "+w.b); // 计算 f 乘 w.b，结果记作 term
                        low=ir.emit(lines,"add i64 "+low+", "+term); // 让 low 加上 term
                    } // 这个分支到这里结束
                    if (w.c!=null) low=ir.emit(lines,"add i64 "+low+", "+w.c); // 若 w.c 已经有值，就把两项加起来，结果记作 low
                    String wide=ir.emit(lines,"zext i64 "+low+" to i128"); // 高位补零，把 low 从 i64 转为 i128
                    String prod=ir.emit(lines,"mul i128 "+wide+", "+(weights==null?Long.toString(d):weights.wide)); // 把两项相乘，结果记作 prod
                    String high=ir.emit(lines,"lshr i128 "+prod+", 64"); // 把 prod 右移 64 位，高位补零
                    lines.add(names.get(dst)+" = trunc i128 "+high+" to i32"); // 只保留低位，把 high 从 i128 转为 i32
                    bounds.put(names.get(dst),new Span(0,d-1)); // 记下 dst 替换后的名字的取值范围，供后续判断使用
                } else if (dst.equals(l.next().get(l.index()))) { // 这里处理 dst 与循环下标的回边值相同的情况
                    lines.add(names.get(dst)+" = add i32 "+start.get(l.index())+", "+(j+1)); // 把两项加起来
                } else if (plan.period()!=0 && line.endsWith(" = srem i32 "+l.index()+", "+plan.period())) { // 检查周期长度是否合适
                    lines.add(names.get(dst)+" = add i32 "+phase+", "+j); // 计算 phase 加 j
                } else lines.add(renameValues(line,names)); // 复制这条指令，同时换成当前路径的新名字
            } // 对 line 的处理结束，继续看下一项
            current=new LinkedHashMap<>(); // 建表记录当前有效的值
            for (String name:l.initial().keySet()) current.put(name,renameValues(l.next().get(name),names)); // 逐个检查循环头里需要从上一轮传过来的值
        } // 本轮处理完，更新 j 再检查循环条件
        return current; // 返回当前有效的值
    } // indexedLanes 处理完毕

    private void rollResidue(Loop l,BasicBlock body,BasicBlock tail,int width,int extra, // 在展开后的循环中滚动维护下标余数
                             String counter,Map<String,Span> bounds) { // 用 counter 跟踪进度，把能确定的取值范围记到 bounds
        Integer first=constant(l.start()); // 尝试读出循环起点，不能确定为整数时得到 null
        if (first==null || first<0) return; // 如果 first 还没确定或 first 小于 0，就提前返回
        Map<String,Integer> shifts=new LinkedHashMap<>(); // 建表记录移位量
        shifts.put(counter,0); // 组首下标相对自己偏移零，后续偏移都以它为基准
        Map<Integer,String> residues=new LinkedHashMap<>(); // 建表记录各项余数
        List<String> lines=new ArrayList<>(); // 准备存放指令文本
        for (String line:body.lines) { // 逐行检查循环体的指令
            int at=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            if (at>0) { // 这里处理 at 大于 0 的情况
                Matcher op=BINARY.matcher(line.substring(at+3)); // 按整数二元运算的格式匹配，提取运算符和左右两项
                if (op.matches() && shifts.containsKey(op.group(2))) { // 匹配到整数二元运算且 shifts 中有左操作数时进入这个分支
                    Integer c=constant(op.group(3)); // 检查右操作数能否直接读成整数常量
                    int j=shifts.get(op.group(2)); // 查找移位量，用左操作数定位
                    String dst=line.substring(0,at); // 取等号左侧定义的结果名
                    if (op.group(1).equals("add") && c!=null && c>0 && c<width-j) // 检查运算类型和操作数
                        shifts.put(dst,j+c); // 记下移位量，按 dst 查找
                    else if (op.group(1).equals("srem") && c!=null && c>1 && c<=Integer.MAX_VALUE-width // 检查结果是否会超出整数范围
                            && (c&(c-1))!=0) { // 另外还要判断 c&(c-1) 不为零
                        String phase=residues.computeIfAbsent(c,k-> // 查已有记录，还没有才创建并缓存，避免重复生成
                            width%k==0 && extra%k==0 ? Integer.toString(first%k) : ir.fresh()); // 一组和剩余部分都正好跨过整数个周期时，起始余数固定
                        bounds.put(dst,new Span(0,c-1)); // 记下 dst 的取值范围，供后续判断使用
                        int offset=j%c; // 用 j 除以 c 取余数
                        if (offset==0) line=dst+" = add i32 "+phase+", 0"; // 若 offset 为零，就把结果名和右侧计算拼成一条新的 IR 指令
                        else { // 偏移不为零时，平移已有余数并在越过周期时绕回去
                            String diff=ir.emit(lines,"add i32 "+phase+", "+(offset-c)); // 把两项加起来，结果记作 diff
                            String sign=ir.emit(lines,"ashr i32 "+diff+", 31"); // 将符号位铺满，负数得到全 1，其他数得到 0
                            String fix=ir.emit(lines,"and i32 "+sign+", "+c); // 保留 sign 和 c 中同时为 1 的位
                            line=dst+" = add i32 "+diff+", "+fix; // 把结果名和右侧计算拼成一条新的 IR 指令
                        } // 这个分支到这里结束
                    } // 这个分支到这里结束
                } // 这个分支到这里结束
            } // 这个分支到这里结束
            lines.add(line); // 把这条指令原样加入新列表
        } // 对 line 的处理结束，继续看下一项
        if (residues.isEmpty()) return; // 如果各项余数为空，就提前返回
        String branch=lines.remove(lines.size()-1); // 移除 lines.size()-1，把取出的内容留给 branch
        for (var e:residues.entrySet()) { // 逐项取出 residues 里的键和对应的值
            int d=e.getKey(); // 取出当前表项的键，定位对应的对象
            String phase=e.getValue(); // 取出当前表项中保存的当前相位
            if (constant(phase)!=null) continue; // 如果 phase 的整数值已经有值，就跳过这一项
            bounds.put(phase,new Span(0,d-1)); // 记下 phase 的取值范围，供后续判断使用
            String full=phaseStep(lines,phase,width%d,d); // 用比较和选择实现一次有限范围内的绕回
            String edges="[ "+first%d+", %"+l.before().name+" ], [ "+full+", %"+body.name+" ]"; // 把各部分拼成 edges 所需的文本
            if (tail!=null) { // 这里处理 tail 已经有值的情况
                String last=tail.lines.remove(tail.lines.size()-1); // 移除指定位置的项，把取出的内容留给 last
                String partial=phaseStep(tail.lines,phase,(width+extra)%d,d); // 用比较和选择实现一次有限范围内的绕回
                tail.lines.add(last); // 向 tail 块追加 last
                edges+=", [ "+partial+", %"+tail.name+" ]"; // 累加到 edges
            } // 这个分支到这里结束
            lines.add(0,phase+" = phi i32 "+edges); // 为每条来边列出对应的值，运行时只取其中一个
        } // 对 e 的处理结束，继续看下一项
        lines.add(branch); // 把 branch 加入 lines
        body.lines=lines; // 把整理后的指令写回 body 块
    } // rollResidue 处理完毕

    private String phaseStep(List<String> out,String phase,int k,int d) { // 用比较和选择实现一次有限范围内的绕回
        if (k==0) return phase; // 如果 k 为零，就返回 phase
        String small=ir.emit(out,"icmp slt i32 "+phase+", "+(d-k)); // 判断左边是否小于右边
        String plain=ir.emit(out,"add i32 "+phase+", "+k); // 让 phase 加上 k
        String reduced=ir.emit(out,"add i32 "+phase+", "+(k-d)); // 把两项加起来，结果记作 reduced
        return ir.emit(out,"select i1 "+small+", i32 "+plain+", i32 "+reduced); // small 为真时取 plain，否则取 reduced，返回结果名
    } // phaseStep 处理完毕

    private void indexedStream(Map<String,BasicBlock> blocks,Loop l,BasicBlock fallback, // 为含下标的递推生成多步执行路径
                               Map<String,String> fastNames,Map<String,Span> bounds,int first) { // fastNames 把原变量对应到快速循环里的名字，first 是起点
        IndexedRecurrence plan=IndexedRecurrence.analyze(l.index(),l.initial(),l.next(),l.instructions(),first); // 解析更新式，求出系数、周期和可用批宽
        if (plan==null) return; // plan 还没确定时，提前返回
        int width=plan.width(), p=plan.period(), tail=p%width; // 取每组宽度和周期长度，算每周期还剩几项不够一组
        Integer end=constant(l.limit()); // 检查循环的终止边界是不是已知整数
        int minimum=plan.variable()==null ? width : 128; // plan.variable() 还没确定时取 width，否则取 128
        if ((long)first+minimum>plan.cap() || end!=null && (end>plan.cap() || (long)end-first<minimum)) return; // 检查所需信息是否齐全，有一项不合要求就提前返回
        List<String> setup=l.before().lines; // 取出前置块中待处理的指令列表
        setup.remove(setup.size()-1); // 从 setup 去掉 setup.size()-1
        String enter=ir.emit(setup,"icmp sge i32 "+l.limit()+", "+(first+minimum)); // 判断左边是否大于等于右边
        if (plan.cap()<Integer.MAX_VALUE) { // 这里处理 plan.cap() 小于整数上限的情况
            String safe=ir.emit(setup,"icmp sle i32 "+l.limit()+", "+plan.cap()); // 判断左边是否小于等于右边
            enter=ir.emit(setup,"and i1 "+enter+", "+safe); // 所有条件都成立才通过
        } // 这个分支到这里结束
        String seed=l.initial().get(plan.state()); // 查找从循环外第一次进入时带来的值
        RuntimeWeights weights=null; // 先用 null 表示 weights 还没确定
        if (plan.variable()!=null) { // 这里处理 plan.variable() 已经有值的情况
            String positive=ir.emit(setup,"icmp ule i32 "+plan.variable()+", "+plan.modulus()); // 按无符号数判断左边是否小于等于右边
            String small=ir.emit(setup,"icmp ult i32 "+seed+", "+plan.variable()); // 按无符号数判断左边是否小于右边
            String safe=ir.emit(setup,"and i1 "+small+", "+positive); // 所有条件都成立才通过
            enter=ir.emit(setup,"and i1 "+enter+", "+safe); // 所有条件都成立才通过
            BasicBlock init=new BasicBlock("p6weights"+ir.nextOptimized++); // 新建保存 init 路径指令的基本块
            setup.add("br i1 "+enter+", label %"+init.name+", label %"+fallback.name); // 条件为真就去 init，否则去 fallback
            blocks.put(init.name,init); // 把 init 按标签加入块表
            l=new Loop(init,l.head(),l.body(),l.initial(),l.next(),l.index(),l.limit()); // 把入口、头、体和跨轮状态装在一起，方便后面分析
            setup=init.lines; // 取出 init 中待处理的指令列表
            weights=runtimeWeights(plan,setup); // 在运行时计算模数相关的各通道系数
            enter=null; // 暂时还没有找到能否进入快速路径
        } else if (constant(seed)==null) { // 这里处理 seed 的整数值还没确定的情况
            String small=ir.emit(setup,"icmp ult i32 "+seed+", "+plan.modulus()); // 按无符号数判断左边是否小于右边
            enter=ir.emit(setup,"and i1 "+enter+", "+small); // 所有条件都成立才通过
        } // 这个分支到这里结束
        BasicBlock batch=new BasicBlock("p6indexed"+ir.nextOptimized++); // 新建处理一整组的基本块
        Map<String,String> state=new LinkedHashMap<>(); // 建表记录本轮各状态的值
        for (String key:l.initial().keySet()) state.put(key,ir.fresh()); // 逐个检查循环头里需要从上一轮传过来的值，把 key 对应的值更新为新的临时名
        bounds.put(state.get(l.index()),new Span(first,plan.cap()-width)); // 记下 state[循环下标]的取值范围，供后续判断使用
        bounds.put(state.get(plan.state()),new Span(0,plan.modulus()-1L)); // 记下该结果的取值范围，供后续判断使用
        Set<String> checks=new LinkedHashSet<>(); // 记录哪些范围还需要额外的运行时检查，同一个值只记一次
        Span observed=new Span(0,plan.modulus()-1L); // 用 0 和 plan.modulus()-1L 确定范围两端
        Map<String,Span> ranges=ir.ranges.inductionRanges(l,checks,Map.of(plan.state(),observed,l.next().get(plan.state()),observed)); // 把已证实的区间传入归纳分析
        if (checks.isEmpty() || checks.equals(Set.of(plan.state()))) // 没有额外要求，或只要求检查当前递推量，就能沿用推导的范围
            ranges.forEach((name,span)->bounds.put(state.get(name),span)); // 依次处理 ranges 中的每个条目
        String phase=p==0?state.get(l.index()):ir.fresh(); // p 为零时取 state[循环下标]，否则取新的临时名
        Map<String,String> after=indexedLanes(l,plan,batch.lines,state,phase,width,bounds,weights); // 为各步组合输入状态、循环下标和常量项
        String nextPhase=p==0?null:ir.emit(batch.lines,"add i32 "+phase+", "+width); // 让 phase 加上 width，条件不符就留空
        if (tail==0) { // 这里处理 tail 为零的情况
            if (p!=0) { // 这里处理 p 不为零的情况
                String wrap=ir.emit(batch.lines,"icmp eq i32 "+nextPhase+", "+p); // 判断 nextPhase 是否等于 p
                String cycle=ir.emit(batch.lines,"select i1 "+wrap+", i32 0, i32 "+nextPhase); // 用 select 根据条件取值，结果记作 cycle
                batch.lines.add(0,phase+" = phi i32 [ 0, %"+l.before().name+" ], [ "+cycle+", %"+batch.name+" ]"); // 把初次进入和回跳时的值合到一起
            } // 这个分支到这里结束
            finishBatch(blocks,l,fallback,fastNames,batch,enter,width,state,after); // 连接批处理入口、回边和原标量循环
            rollResidue(l,batch,null,width,0,state.get(l.index()),bounds); // 在展开后的循环中滚动维护下标余数
            return; // 提前结束当前方法
        } // 上面的情况会直接返回，其余情况继续往下判断
        BasicBlock edge=new BasicBlock("p6edge"+ir.nextOptimized++), rest=new BasicBlock("p6rest"+ir.nextOptimized++); // 为不同的执行路径分别创建基本块
        String last=ir.emit(setup,"sub i32 "+l.limit()+", "+width); // 计算循环边界减 width，结果记作 last
        setup.add(enter==null ? "br label %"+batch.name : "br i1 "+enter+", label %"+batch.name+", label %"+fallback.name); // 让当前块直接跳到 batch
        String enough=ir.emit(batch.lines,"icmp sle i32 "+after.get(l.index())+", "+last); // 判断左边是否小于等于右边
        String inside=ir.emit(batch.lines,"icmp sle i32 "+nextPhase+", "+(p-width)); // 判断左边是否小于等于右边
        String repeat=ir.emit(batch.lines,"and i1 "+enough+", "+inside); // 所有条件都成立才通过
        batch.lines.add("br i1 "+repeat+", label %"+batch.name+", label %"+edge.name); // 条件为真就去 batch，否则去 edge
        edge.lines.add("br i1 "+enough+", label %"+rest.name+", label %"+fallback.name); // 条件为真就去 rest，否则去 fallback
        Map<String,String> partial=indexedLanes(l,plan,rest.lines,after,Integer.toString(p-tail),tail,bounds,weights); // 为各步组合输入状态、循环下标和常量项
        String again=ir.emit(rest.lines,"icmp sle i32 "+partial.get(l.index())+", "+last); // 判断左边是否小于等于右边
        rest.lines.add("br i1 "+again+", label %"+batch.name+", label %"+fallback.name); // 条件为真就去 batch，否则去 fallback
        batch.lines.add(0,phase+" = phi i32 [ 0, %"+l.before().name+" ], [ "+nextPhase+", %"+batch.name // 把初次进入和回跳时的值合到一起
                +" ], [ 0, %"+rest.name+" ]"); // 剩余部分处理完毕，下个周期的位置重新从零算
        int pos=0; // 把位置设为 0
        for (String key:l.initial().keySet()) { // 逐个检查循环头里需要从上一轮传过来的值
            String in=", [ "+partial.get(key)+", %"+rest.name+" ]"; // 把各部分拼成 in 所需的文本
            batch.lines.add(pos,state.get(key)+" = phi i32 [ "+l.initial().get(key)+", %"+l.before().name // 把初次进入和回跳时的值合到一起
                    +" ], [ "+after.get(key)+", %"+batch.name+" ]"+in); // 完成一组后从 batch 接收新值，再补上其他可能的来边
            if (!fallback.lines.get(pos).startsWith(fastNames.get(key)+" = phi ")) throw new IllegalStateException(); // 检查合流时各个输入的来源
            fallback.lines.set(pos,fallback.lines.get(pos)+", [ "+after.get(key)+", %"+edge.name+" ]"+in); // 把改写后的内容放回回退路径的指令的对应位置
            pos++; // 把位置加一
        } // 对 key 的处理结束，继续看下一项
        blocks.put(batch.name,batch); // 把 batch 按标签加入块表
        blocks.put(edge.name,edge); // 把 edge 按标签加入块表
        blocks.put(rest.name,rest); // 把 rest 按标签加入块表
        rollResidue(l,batch,rest,width,tail,state.get(l.index()),bounds); // 在展开后的循环中滚动维护下标余数
    } // indexedStream 处理完毕

    private void expandObservedRecurrence(Map<String,BasicBlock> blocks, Loop l, BasicBlock fallback, // 展开仍需提供各步中间结果的递推
                                          Map<String,String> fastNames,Map<String,Span> bounds) { // 通过 fastNames 找到展开后的名字，用 bounds 查它们的范围
        int width=8; // 把每批处理的项数设为 8
        Integer first=constant(l.start()); // 尝试读出循环起点，不能确定为整数时得到 null
        if (first==null || first<0 || first>Integer.MAX_VALUE-width || l.initial().size()>5 || l.instructions().size()>20) return; // 检查循环体长度和处理成本，有一项不合要求就提前返回
        StreamUpdate update=independentUpdate(l,null); // 分离只依赖自身状态的仿射更新式
        if (update==null) { // 这里处理 update 还没确定的情况
            indexedStream(blocks,l,fallback,fastNames,bounds,first); // 为含下标的递推生成多步执行路径
            return; // 提前结束当前方法
        } // 上面的情况会直接返回，其余情况继续往下判断
        String value=update.state, result=l.next().get(value); // 区分本轮开始拿到的值和结束时要交给下一轮的值
        long d=update.modulus, multiplier=Long.divideUnsigned(-1L,d)+1; // 找到模数，准备替代逐轮取余的乘法系数
        List<String> setup=l.before().lines; // 取出前置块中待处理的指令列表
        setup.remove(setup.size()-1); // 从 setup 去掉 setup.size()-1
        String enter=ir.emit(setup,"icmp sge i32 "+l.limit()+", "+(first+width)); // 判断左边是否大于等于右边
        if (constant(l.initial().get(value))==null) { // 这里处理解析出的整数还没确定的情况
            String safe=ir.emit(setup,"icmp ult i32 "+l.initial().get(value)+", "+d); // 按无符号数判断左边是否小于右边
            enter=ir.emit(setup,"and i1 "+enter+", "+safe); // 所有条件都成立才通过
        } // 这个分支到这里结束
        BasicBlock group=new BasicBlock("p6stream"+ir.nextOptimized++); // 新建保存 group 路径指令的基本块
        Map<String,String> state=new LinkedHashMap<>(); // 建表记录本轮各状态的值
        for (String name:l.initial().keySet()) state.put(name,ir.fresh()); // 逐个检查循环头里需要从上一轮传过来的值，把 name 对应的值更新为新的临时名
        bounds.put(state.get(l.index()),new Span(first,Integer.MAX_VALUE-width)); // 记下 state[循环下标]的取值范围，供后续判断使用
        bounds.put(state.get(value),new Span(0,d-1)); // 记下 state[value]的取值范围，供后续判断使用
        Set<String> checks=new LinkedHashSet<>(); // 收集推算取值范围所依赖的前提条件
        Map<String,Span> ranges=ir.ranges.inductionRanges(l,checks); // 无已有证明时推导归纳变量范围
        if (checks.isEmpty() || checks.equals(Set.of(value))) // 只需检查递推变量本身时，这些范围就可以用于快速路径
            ranges.forEach((name,span)->bounds.put(state.get(name),span)); // 依次处理 ranges 中的每个条目
        String x=ir.emit(group.lines,"zext i32 "+state.get(value)+" to i64"); // 高位补零，将值扩到更宽的类型
        Map<String,String> after=new LinkedHashMap<>(state); // 复制本轮各状态的值，后面的修改只影响这份副本
        long scale=1,offset=0; // 还没合并任何一轮，旧值乘 1 再加 0 保持不变
        for (int lane=0;lane<width;lane++) { // 循环变量 lane 从 0 开始，lane 小于 width 时继续
            scale=(scale*update.affine.scale)%d; // 用当前值除以 d 取余数
            offset=(offset*update.affine.scale+update.affine.offset)%d; // 用当前值除以 d 取余数
            Map<String,String> names=new LinkedHashMap<>(after); // 复制更新后的值，后面的修改只影响这份副本
            names.put(l.condition(),"true"); // 登记替换关系，后面用真代替 l 的循环条件
            for (String line:l.instructions()) { // 按原顺序检查循环体里的每条计算指令
                int at=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
                String dst=at<0 ? "" : line.substring(0,at); // 按“这行没有定义新值”的判断结果选择目标的取值
                if (at>=0) names.put(dst,ir.fresh()); // 若这行定义了新值，就为这份副本中的结果分配新名字，避免和原定义冲突
                if (dst.equals(result)) { // 这里处理 dst 与 result 相同的情况
                    String low=ir.emit(group.lines,"mul i64 "+x+", "+(scale*multiplier)); // 把两项相乘，结果记作 low
                    if (offset!=0) low=ir.emit(group.lines,"add i64 "+low+", "+(offset*multiplier)); // 若 offset 不为零，就把两项加起来，结果记作 low
                    String fraction=ir.emit(group.lines,"zext i64 "+low+" to i128"); // 高位补零，把 low 从 i64 转为 i128
                    String prod=ir.emit(group.lines,"mul i128 "+fraction+", "+d); // 让 fraction 乘以 d
                    String high=ir.emit(group.lines,"lshr i128 "+prod+", 64"); // 把 prod 右移 64 位，高位补零
                    group.lines.add(names.get(dst)+" = trunc i128 "+high+" to i32"); // 只保留低位，把 high 从 i128 转为 i32
                    bounds.put(names.get(dst),new Span(0,d-1)); // 记下 dst 替换后的名字的取值范围，供后续判断使用
                } else if (at>=0 && line.startsWith(dst+" = srem i32 "+result+", ")) { // 检查取余的输入和用途
                    Integer m=constant(line.substring(line.lastIndexOf(' ')+1)); // 检查这个操作数能否直接读成整数常量
                    if (m!=null && m>0 && (m & (m-1))==0) // 检查所需信息是否齐全
                        group.lines.add(names.get(dst)+" = and i32 "+names.get(result)+", "+(m-1)); // 按位与留下两边共同为 1 的位
                    else group.lines.add(renameValues(line,names)); // 复制这条指令，同时换成当前路径的新名字
                } else group.lines.add(renameValues(line,names)); // 复制这条指令，同时换成当前路径的新名字
            } // 对 line 的处理结束，继续看下一项
            after=new LinkedHashMap<>(); // 建表记录更新后的值
            for (String name:l.initial().keySet()) after.put(name,renameValues(l.next().get(name),names)); // 逐个检查循环头里需要从上一轮传过来的值，把这次算出的值记到 after，后面用同一名字就能取到
        } // 本轮处理完，更新 lane 再检查循环条件
        finishBatch(blocks,l,fallback,fastNames,group,enter,width,state,after); // 连接批处理入口、回边和原标量循环
        rollResidue(l,group,null,width,0,state.get(l.index()),bounds); // 在展开后的循环中滚动维护下标余数
    } // expandObservedRecurrence 处理完毕

    private record Accumulation(String state,String sum,String result,String term,int modulus,int multiplier) {} // 记录归约变量、中间和、贡献项与模数

    static int inputScale(Matcher op,String state) { // 从二元表达式提取状态项的倍率
        if (!op.matches()) return 0; // 如果没有匹配到模式 op，就返回零
        boolean left=state.equals(op.group(2)); // 记下 state 和 op 匹配出的第 2 项是否相同
        if (!left && !state.equals(op.group(3))) return 0; // 如果左侧不符合条件且 state 与 op 匹配出的第 3 项不同，就返回零
        Integer n=constant(op.group(left?3:2)); // 检查 op 匹配的内容能否直接读成整数常量
        if (n==null) return 0; // n 还没确定时，返回零
        if (op.group(1).equals("mul")) return n; // 如果操作是 mul，就返回 n
        return left && op.group(1).equals("shl") && n>=0 && n<=30?1<<n:0; // 根据条件在 1<<n 和 0 中选一个
    } // inputScale 处理完毕

    private Accumulation reduction(Loop l) { // 匹配累计状态、贡献项和可选的取模操作
        if (l.initial().size()!=2 || l.instructions().size()>24) return null; // 如果循环初值的数量不等于 2 或循环体内的指令数大于 24，就返回 null
        String state=null; // 暂时还没有找到状态变量
        for (String name:l.initial().keySet()) if (!name.equals(l.index())) state=name; // 逐个检查循环头里需要从上一轮传过来的值
        if (state==null || l.initial().get(state).equals("undef")) return null; // 如果 state 还没确定或 state 的初值与 “undef” 相同，就返回 null
        Map<String,String> defs=new LinkedHashMap<>(); // 建表记录每个名字对应的定义
        Map<String,Integer> uses=new LinkedHashMap<>(); // 建表记录每个结果被使用的次数
        boolean load=false; // 把 load 标为假
        for (String line:l.instructions()) { // 按原顺序检查循环体里的每条计算指令
            int eq=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            if (eq<0) return null; // 如果这行没有定义新值，就返回 null
            String rhs=line.substring(eq+3); // 跳过等号和空格，只保留右侧的计算内容
            if (READ32.matcher(line).matches()) load=true; // 若匹配到整数读取，就把 load 标为真
            else if (!safeArithmetic(rhs)) return null; // 如果算术操作不能直接提前执行，就返回 null
            defs.put(line.substring(0,eq),rhs); // 按结果名记住生成它的指令，方便稍后反查
            Matcher m=REGISTER.matcher(rhs); // 准备找出这段文字里所有以 % 开头的名字
            while (m.find()) uses.merge(m.group(),1,Integer::sum); // 在这条指令里继续查找寄存器名
        } // 对 line 的处理结束，继续看下一项
        String result=l.next().get(state); // 查找下一轮要接着用的值，对应 state
        if (!load || uses.containsKey(result) || uses.getOrDefault(state,0)!=1) return null; // 检查结果是否还有其他用途，有一项不合要求就返回 null
        Matcher rem=BINARY.matcher(defs.getOrDefault(result,"")); // 按整数二元运算的格式匹配，提取运算符和左右两项
        if (!rem.matches() || !rem.group(1).equals("srem")) return null; // 如果没有匹配到整数二元运算或操作不是 srem，就返回 null
        String sum=rem.group(2); // 从匹配结果中取出左操作数
        Integer d=constant(rem.group(3)); // 检查右操作数能否直接读成整数常量
        if (d==null || d<=1 || uses.getOrDefault(sum,0)!=1) return null; // 检查结果是否还有其他用途，有一项不合要求就返回 null
        Matcher addition=BINARY.matcher(defs.getOrDefault(sum,"")); // 按整数二元运算的格式匹配，提取运算符和左右两项
        if (!addition.matches() || !addition.group(1).equals("add")) return null; // 如果没有匹配到整数二元运算或操作不是 add，就返回 null
        String term=addition.group(2).equals(state)?addition.group(3): // 按“左操作数与 state 相同”的判断结果选择当前项的取值
                addition.group(3).equals(state)?addition.group(2):null; // 旧值也可能放在加法右边，这时左边才是新增的量
        if (term!=null) return defs.containsKey(term)?new Accumulation(state,sum,result,term,d,1):null; // 如果 term 已经有值，就提前返回
        for (int j=2;j<=3;j++) { // 循环变量 j 从 2 开始，j 不超过 3 时继续
            String product=addition.group(j),input=addition.group(5-j); // 从匹配结果中分别取出 addition 匹配的内容、addition 匹配的内容
            if (uses.getOrDefault(product,0)!=1 || !defs.containsKey(input)) continue; // 检查结果是否还有其他用途，有一项不合要求就跳到下一轮
            int scale=inputScale(BINARY.matcher(defs.getOrDefault(product,"")),state); // 从二元表达式提取状态项的倍率
            if (scale>=2 && (long)scale*(d-1)<Integer.MAX_VALUE) // 检查结果是否会超出整数范围，满足条件时提前返回
                return new Accumulation(state,sum,result,input,d,scale); // 把各项信息合成 Accumulation 返回
        } // 本轮处理完，更新 j 再检查循环条件
        return null; // 没有找到合适的结果，交给调用者尝试其他办法
    } // reduction 处理完毕

    boolean shortReduction(Map<String,BasicBlock> blocks,Loop l,int trips,int step,String exit, // 为次数较少的递推归约安排批量计算
                           Map<String,Span> loads,Map<String,Span> bounds) { // loads 提供读取值的范围，bounds 接收推导出的新范围
        Accumulation a=reduction(l); // 匹配累计状态、贡献项和可选的取模操作
        if (a==null || !terminator(l.before()).equals("br label %"+l.head().name)) return false; // 检查块末跳转是否符合预期，有一项不合要求就返回假
        long end=(long)constant(l.start())+(long)trips*step; // 用循环初值的整数值加上 (long)trips*step
        String seed=l.initial().get(a.state), product=null; // 取累积变量的初值，再寻找更新时用到的乘积
        if (a.multiplier!=1) for (String line:l.instructions()) { // 这里处理 a.multiplier 不等于 1 的情况
            if (!line.startsWith(a.sum+" = ")) continue; // 跳过其他定义，直接找取余之前那次求和
            Matcher sum=BINARY.matcher(line.substring(a.sum.length()+3)); // 按整数二元运算的格式匹配，提取运算符和左右两项
            if (!sum.matches()) return false; // 如果没有匹配到整数二元运算，就返回假
            product=sum.group(sum.group(2).equals(a.term)?3:2); // 从匹配结果中取出 sum 匹配的内容
        } // 对 line 的处理结束，继续看下一项
        if (a.multiplier!=1 && product==null) return false; // 如果 a.multiplier 不等于 1 且 product 还没确定时，返回假
        int split=0; // 把分界位置设为 0
        long[] powers=new long[trips+1]; // 准备数组 powers，按位置保存各项结果
        long weight=1,sum=0; // 从一次都没乘开始，逐轮累积每一项的权重
        for (int i=trips;i>=0;i--) { // 用 i 从后往前检查，先看后面的结果再找前面的来源
            powers[i]=weight; // 把 weight 作为当前的 powers[i]
            sum+=weight; // 累加到 sum
            weight=weight*a.multiplier%a.modulus; // 用当前值除以 a.modulus 取余数
        } // 本轮处理完，更新 i 再检查循环条件
        long cap=Math.min(Integer.MAX_VALUE/(1L+a.multiplier), // 取较小值，结果记作 cap
                Integer.MAX_VALUE-(a.modulus-1L)*a.multiplier); // 给旧余数乘上系数的结果留足空间，避免再加新项时溢出
        cap=Math.min(cap,Integer.MAX_VALUE/sum); // 取较小值，结果记作 cap
        if (cap<1) return false; // 如果 cap 小于 1，就返回假
        List<String> source=new ArrayList<>(),slow=new ArrayList<>(); // 分别记录原始内容、逐项执行的路径
        Map<String,String> scalar=new LinkedHashMap<>(l.initial()); // 复制循环初值，后面的修改只影响这份副本
        scalar.put(l.condition(),"true"); // 记下标量路径对应的值，按 l 的循环条件查找
        List<String> terms=new ArrayList<>(List.of(seed)); // 复制 List.of(seed)，后面的修改只影响这份副本
        Map<String,String> names=new LinkedHashMap<>(l.initial()); // 复制循环初值，后面的修改只影响这份副本
        names.put(l.condition(),"true"); // 登记替换关系，后面用真代替 l 的循环条件
        for (int i=0;i<trips;i++) { // 循环变量 i 从 0 开始，i 小于 trips 时继续
            names.put(l.index(),Long.toString(constant(l.start())+(long)i*step)); // 记住原名字对应的新值，改写后续引用时直接查表
            scalar.put(l.index(),names.get(l.index())); // 记下标量路径对应的值，按循环下标查找
            for (String line:l.instructions()) { // 按原顺序检查循环体里的每条计算指令
                int at=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
                String name=line.substring(0,at); // 取等号左侧定义的结果名
                boolean delayed=name.equals(product) || name.equals(a.sum) || name.equals(a.result); // 标出要留到整组末尾统一处理的乘法、加法和取余
                String temp=ir.emit(slow,renameValues(line.substring(at+3),scalar)); // 换成这份副本的名字，再生成对应的指令
                if (loads.containsKey(name)) bounds.put(temp,loads.get(name)); // 若 loads 中有 name，就记下 temp 的取值范围，供后续判断使用
                scalar.put(name,temp); // 记下标量路径对应的值，按 name 查找
                if (delayed) continue; // 如果标记 delayed 为真，就跳过这一项
                String value=ir.emit(source,renameValues(line.substring(at+3),names)); // 换成这份副本的名字，再生成对应的指令
                if (loads.containsKey(name)) bounds.put(value,loads.get(name)); // 若 loads 中有 name，就记下 value 的取值范围，供后续判断使用
                if (name.equals(a.term)) terms.add(value); // 若 name 与 a.term 相同，就把 value 加入 terms
                names.put(name,value); // 登记替换关系，后面用 value 代替 name
            } // 对 line 的处理结束，继续看下一项
            if (i==0) split=source.size(); // 若 i 为零，就统计原始内容的数量
            scalar.put(a.state,scalar.get(a.result)); // 记下标量路径对应的值，按 a.state 查找
        } // 本轮处理完，更新 i 再检查循环条件
        if (terms.size()!=trips+1) throw new IllegalStateException("unmatched private term"); // 如果参与计算的各项的数量不等于 trips+1，就报告这里无法继续处理
        String mask=reducePairs(source,"or i32",terms); // 成对合并各项，形成树形归约
        String ok=ir.emit(source,"icmp ule i32 "+mask+", "+cap); // 按无符号数判断 mask 是否小于等于 cap
        BasicBlock fast=new BasicBlock("p6weighted"+ir.nextOptimized++); // 新建批量计算的基本块
        List<String> pieces=new ArrayList<>(),lines=fast.lines; // pieces 用来收集各项，lines 是要写入的快速路径指令表
        for (int i=0;i<terms.size();i++) { // 用 i 逐项遍历参与计算的各项
            if (powers[i]==0) continue; // 如果 powers[i] 为零，就跳过这一项
            String t=terms.get(i); // 用 i 在参与计算的各项里查找对应项
            pieces.add(powers[i]==1?t:ir.emit(lines,"mul i32 "+t+", "+powers[i])); // 把两项相乘
        } // 本轮处理完，更新 i 再检查循环条件
        String total=reducePairs(lines,"add i32",pieces); // 成对合并各项，形成树形归约
        if (pieces.size()>1) bounds.put(total,new Span(0,sum*cap)); // 若拆出的各部分的数量大于 1，就记下 total 的取值范围，供后续判断使用
        String answer=ir.emit(lines,"srem i32 "+total+", "+a.modulus); // 求有符号余数，结果记作 answer
        source.add("br i1 "+ok+", label %"+fast.name+", label %"+l.body().name); // 条件为真就去 fast，否则去循环体
        l.before().lines.remove(l.before().lines.size()-1); // 移除 l.before() 的旧终结指令，为新跳转留位置
        BasicBlock check=new BasicBlock("p6more"+ir.nextOptimized++); // 新建检查条件的基本块
        l.before().lines.addAll(source.subList(0,split)); // 把这段指令接到 l.before() 块
        String first=ir.emit(l.before().lines,"icmp ule i32 "+terms.get(1)+", "+cap); // 按无符号数判断左边是否小于等于右边
        l.before().lines.add("br i1 "+first+", label %"+check.name+", label %"+l.body().name); // 条件为真就去 check，否则去循环体
        check.lines.addAll(source.subList(split,source.size())); // 把这段指令接到 check 块
        blocks.put(check.name,check); // 把 check 按标签加入块表
        lines.add("br label %"+l.head().name); // 让当前块直接跳到循环头
        slow.add("br label %"+l.head().name); // 让当前块直接跳到循环头
        l.body().lines=slow; // 把整理后的指令写回循环体块
        String compare=l.head().lines.get(l.head().lines.size()-2); // 取倒数第二行，也就是末尾跳转之前的指令
        l.head().lines=new ArrayList<>(List.of( // 把整理后的指令写回循环头块
                a.state+" = phi i32 [ "+answer+", %"+fast.name+" ], [ "+scalar.get(a.state)+", %"+l.body().name+" ]", // 为每条来边列出对应的值，运行时只取其中一个
                l.index()+" = add i32 "+end+", 0",compare,"br label %"+exit)); // 加零让值保持不变，同时保留原来的结果名
        blocks.put(fast.name,fast); // 把 fast 按标签加入块表
        return true; // 告诉调用者这次尝试成功了
    } // shortReduction 处理完毕

    private boolean vectorTerms(Loop l,Accumulation a,String iv,int width,boolean reverse,List<String> setup, // 用向量计划生成一批归约贡献项
                                List<String> code,List<String> terms) { // code 存生成的指令，terms 单独收集最后需要合并的各项
        BasicBlock reduced=new BasicBlock(l.body().name); // 新建保存 reduced 路径指令的基本块
        for (String line:l.body().lines) // 逐行检查循环体的指令
            if (!line.startsWith(a.sum+" = ") && !line.startsWith(a.result+" = ")) reduced.lines.add(line); // 跳过旧的求和和取余，后面会一次处理整组
        Vectorizer.VectorPack pack=ir.vectors.new VectorPack(new Loop(l.before(),l.head(),reduced,l.initial(),l.next(),l.index(),l.limit())); // 创建 ir.vectors，供 vectorTerms 使用
        pack.reverse=reverse; // 让向量化代码使用与原循环相同的访问方向
        String first=reverse?ir.emit(pack.lines,"sub i32 "+iv+", 3"):iv; // 根据条件决定是否用 iv 减去 3
        for (int i=0;i<width;i+=4) { // 循环变量 i 从 0 开始，i 小于 width 时继续
            if (!pack.emitPack(first,i,Map.of(),true) || !pack.values.containsKey(a.term)) return false; // 如果 emitPack 的检查未通过或 pack.values 中没有 a.term，就返回假
            terms.add(pack.values.get(a.term)); // 把 pack.values[a.term] 加入 terms
        } // 本轮处理完，更新 i 再检查循环条件
        setup.addAll(pack.setup); // 将 pack.setup 一起加入 setup
        code.addAll(pack.lines); // 将 pack 的指令一起加入 code
        return true; // 返回真，表示这个条件成立
    } // vectorTerms 处理完毕

    private boolean scalarTerms(BasicBlock unrolled,Accumulation a,Map<String,String> fastNames, // 按标量顺序复制并收集每一步的贡献项
                                String index,String iv,int width,List<String> code,List<String> terms) { // 用 iv 代替原下标 index，从展开的 width 轮中提取各项
        Map<String,String> renames=new LinkedHashMap<>(); // 建表记录新旧名字的对应关系
        renames.put(fastNames.get(index),iv); // 登记替换关系，后面用 iv 代替 fastNames[index]
        String carried=fastNames.get(a.state), partial=null, scaled=null; // 分别跟踪上轮结果、取余前的和以及旧值乘上系数的结果
        for (String line:unrolled.lines.subList(0,unrolled.lines.size()-1)) { // 逐行检查计算部分，最后一条跳转单独处理
            int eq=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            if (eq<0) return false; // 如果这行没有定义新值，就返回假
            String dest=line.substring(0,eq), rhs=line.substring(eq+3); // 分开定义出的新名和它的运算，方便识别递推里的每一步
            Matcher op=BINARY.matcher(rhs); // 按整数二元运算的格式匹配，提取运算符和左右两项
            String previous=a.multiplier==1?carried:scaled; // a.multiplier 等于 1 时取 carried，否则取 scaled
            if (a.multiplier!=1 && inputScale(op,carried)==a.multiplier) { // 倍数不为 1 时，先找出把旧值乘上该倍数的那条指令
                scaled=dest; // 把 dest 作为当前的 scaled
            } else if (op.matches() && op.group(1).equals("add") // 检查整数二元运算的格式和操作数
                    && (op.group(2).equals(previous) || op.group(3).equals(previous))) { // 加法任一边是上一项，另一边就是这轮新增的量
                String term=op.group(op.group(2).equals(previous)?3:2); // 从匹配结果中取出 op 匹配的内容
                terms.add(renameValues(term,renames)); // 复制这条指令，同时换成当前路径的新名字
                partial=dest; // 把 dest 作为当前的 partial
                scaled=null; // 先用 null 表示 scaled 还没确定
            } else if (op.matches() && op.group(1).equals("srem") && op.group(2).equals(partial)) { // 这里处理匹配到整数二元运算且操作是 srem 且左操作数与 partial 相同的情况
                carried=dest; // 把 dest 作为当前的 carried
                partial=null; // 先用 null 表示 partial 还没确定
            } else { // 其他指令仍要保留，为这一份结果重新起名
                renames.put(dest,ir.fresh()); // 为这份副本中的结果分配新名字，避免和原定义冲突
                code.add(renameValues(line,renames)); // 复制这条指令，同时换成当前路径的新名字
            } // 这个分支到这里结束
        } // 对 line 的处理结束，继续看下一项
        return terms.size()==width && partial==null && scaled==null; // 检查数量和结构限制
    } // scalarTerms 处理完毕

    String reducePairs(List<String> code,String op,List<String> terms) { // 成对合并各项，形成树形归约
        while (terms.size()>1) { // 只要参与计算的各项的数量大于 1 就继续下一步
            List<String> combined=new ArrayList<>(); // 准备存放合并后的内容
            for (int i=0;i<terms.size();i+=2) // 用 i 逐项遍历参与计算的各项，每次前进 2 项
                combined.add(i+1==terms.size()?terms.get(i):ir.emit(code,op+" "+terms.get(i)+", "+terms.get(i+1))); // 收集合并后的内容，留给后面统一处理
            terms=combined; // 把 combined 作为当前的 terms
        } // 重新检查循环条件，决定是否继续
        return terms.get(0); // 用 0 在参与计算的各项里查找对应项并返回
    } // reducePairs 处理完毕

    private record WeightedResult(String valid,String value) {} // 一并返回加权结果和它的有效性条件

    private WeightedResult weightedReduction(List<String> code,Accumulation a,String carry, // 按递推倍率加权，同时返回有效性条件
                                              List<String> terms,String mask) { // terms 是要合并的各项，mask 汇总它们用过的二进制位
        long d=a.modulus, power=1, sum=0; // 取出模数，从零次幂开始计算各项权重和权重总和
        long[] weights=new long[terms.size()]; // 准备数组 weights，按位置保存每一项的权重
        for (int i=weights.length-1;i>=0;i--) { // 用 i 从后往前检查，先看后面的结果再找前面的来源
            weights[i]=power; // 把 power 作为当前的 weights[i]
            sum+=power; // 累加到 sum
            power=power*a.multiplier%d; // 用当前值除以 d 取余数
        } // 本轮处理完，更新 i 再检查循环条件
        long cap=Integer.MAX_VALUE-(d-1)*a.multiplier; // 先扣除旧余数最大可能占用的部分，算还能安全加多少
        long initial=power*(d-1); // 用 power 乘以 d-1，算出初值
        long direct=(Long.MAX_VALUE/d-initial)/sum; // 用 long 上限/d-initial 除以 sum 取商
        boolean magic=(d&(d-1))!=0 && direct>=Math.min(cap,1048576L); // 模数不是 2 的幂且误差允许的范围够大时，尝试乘法求余
        cap=Math.min(cap,magic?direct:(Long.MAX_VALUE-initial)/sum); // 取较小值，结果记作 cap
        String ok=ir.emit(code,"icmp ule i32 "+mask+", "+cap); // 按无符号数判断 mask 是否小于等于 cap
        long scale=magic?Long.divideUnsigned(-1L,d)+1:1; // 按“标记 magic 为真”的判断结果选择缩放倍数的取值
        List<String> parts=new ArrayList<>(); // 准备存放拆分出来的各项
        for (int i=0;i<weights.length;i++) { // 用下标 i 遍历 weights 的各项
            long weight=weights[i]*scale; // 用 weights[i] 乘以 scale
            if (weight==0) { // 这里处理 weight 为零的情况
                parts.add("0"); // 把 0 加入 parts
                continue; // 跳过本轮剩下的代码，继续下一轮
            } // 这个分支到这里结束
            String v=ir.emit(code,"zext i32 "+terms.get(i)+" to i64"); // 高位补零，将值扩到更宽的类型
            parts.add(weight==1?v:ir.emit(code,"mul i64 "+v+", "+weight)); // 让 v 乘以 weight
        } // 本轮处理完，更新 i 再检查循环条件
        String total=reducePairs(code,"add i64",parts); // 成对合并各项，形成树形归约
        if (power!=0) { // 这里处理 power 不为零的情况
            String seed=ir.emit(code,"zext i32 "+carry+" to i64"); // 高位补零，把 carry 从 i32 转为 i64
            if (power*scale!=1) seed=ir.emit(code,"mul i64 "+seed+", "+(power*scale)); // 若 power*scale 不等于 1，就把两项相乘，结果记作 seed
            total=ir.emit(code,"add i64 "+seed+", "+total); // 让 seed 加上 total
        } // 这个分支到这里结束
        String value; // 保存全部贡献合并之后的余数
        if (magic) { // 这里处理标记 magic 为真的情况
            String wide=ir.emit(code,"zext i64 "+total+" to i128"); // 高位补零，把 total 从 i64 转为 i128
            String p=ir.emit(code,"mul i128 "+wide+", "+d); // 让 wide 乘以 d
            String r=ir.emit(code,"lshr i128 "+p+", 64"); // 把 p 右移 64 位，高位补零
            value=ir.emit(code,"trunc i128 "+r+" to i32"); // 只保留低位，把 r 从 i128 转为 i32
        } else { // 不适合用乘法时，保留一次普通无符号取余
            String r=ir.emit(code,"urem i64 "+total+", "+d); // 按无符号数取 total 除以 d 的余数
            value=ir.emit(code,"trunc i64 "+r+" to i32"); // 只保留低位，把 r 从 i64 转为 i32
        } // 另一种情况也处理完毕
        return new WeightedResult(ok,value); // 把各项信息合成 WeightedResult 返回
    } // weightedReduction 处理完毕

    boolean deferRemainder(Map<String,BasicBlock> blocks, Loop l, BasicBlock fallback, // 判定能否推迟取余并构造带检查的批量路径
                                    BasicBlock unrolled,int factor, Map<String,String> fastNames, // 传入展开好的循环体、每组份数和新旧变量名的对应关系
                                    boolean reverse,boolean inclusive) { // 两个标记分别说明是否倒着走，以及终点算不算在内
        Accumulation a=reduction(l); // 匹配累计状态、贡献项和可选的取模操作
        Integer start=constant(l.start()), end=constant(l.limit()); // 分别尝试把这几个操作数解析成常量，不能确定时保留 null
        if (a==null || l.start().equals("undef") || l.limit().equals("undef")) return false; // 如果 a 还没确定或循环初值与 “undef” 相同或循环边界与 “undef” 相同，就返回假
        if (reverse) { // 这里处理按倒序处理的情况
            if (end==null || end<0 || end>Integer.MAX_VALUE-32) return false; // 如果 end 还没确定或 end 小于 0 或 end 大于整数上限-32，就返回假
        } else if (inclusive || (start!=null && (start<0 || start>Integer.MAX_VALUE-32))) return false; // 检查结果是否会超出整数范围，有一项不合要求就返回假
        String seed=l.initial().get(a.state); // 查找从循环外第一次进入时带来的值
        Integer base=constant(seed); // 检查 seed 能否直接读成整数常量
        if (base!=null && (base<0 || base>=a.modulus)) return false; // 检查模数和中间结果的范围，满足条件时返回假
        Map<String,String> state=new LinkedHashMap<>(); // 建表记录本轮各状态的值
        for (String name:l.initial().keySet()) state.put(name,ir.fresh()); // 逐个检查循环头里需要从上一轮传过来的值，把 name 对应的值更新为新的临时名
        String iv=state.get(l.index()), carry=state.get(a.state); // 取这一组的起始下标和从上一组带来的累积值
        BasicBlock group=new BasicBlock("p6sum"+ir.nextOptimized++); // 新建保存 group 路径指令的基本块
        List<String> setup=new ArrayList<>(), code=group.lines, terms=new ArrayList<>(); // 分开准备循环前的指令、组内指令和要累加的各项
        int width=32; // 把每批处理的项数设为 32
        boolean vector=a.multiplier==1 && vectorTerms(l,a,iv,width,reverse,setup,code,terms); // 旧值的系数为 1 时各项可以直接相加，先尝试四路并行
        if (!vector) { // 这里处理标记 vector 为假的情况
            width=factor; // 把 factor 作为每批处理的项数
            terms.clear(); // 清空参与计算的各项，避免沿用上次的记录
            if (!scalarTerms(unrolled,a,fastNames,l.index(),iv,width,code,terms)) return false; // 如果 scalarTerms 的检查未通过，就返回假
        } // 这个分支到这里结束
        int distance=width-(inclusive?1:0); // 用 width 减去 inclusive?1:0
        if (start!=null && end!=null && (reverse?(long)start-end:(long)end-start)<distance) return false; // 检查所需信息是否齐全，满足条件时返回假
        String type=vector?V4:"i32"; // 标记 vector 为真时取 V4，否则取 “i32”
        String ok,result; // ok 记录整组计算是否安全，result 存整组的结果
        if (a.multiplier==1) { // 这里处理 a.multiplier 等于 1 的情况
            String total=reducePairs(code,"add "+type,terms); // 成对合并各项，形成树形归约
            String mask=reducePairs(code,"or "+type,terms); // 成对合并各项，形成树形归约
            if (vector) { // 这里处理标记 vector 为真的情况
                total=ir.vectors.horizontal(code,"add",total); // 通过两次重排与合并把四个通道归约成标量
                mask=ir.vectors.horizontal(code,"or",mask); // 通过两次重排与合并把四个通道归约成标量
            } // 对 vector 成立时的处理到这里结束
            long cap=(Integer.MAX_VALUE+1L-a.modulus)/width; // 用整数上限+1L-a.modulus 除以 width 取商
            ok=ir.emit(code,"icmp ule i32 "+mask+", "+cap); // 按无符号数判断 mask 是否小于等于 cap
            total=ir.emit(code,"add i32 "+carry+", "+total); // 让 carry 加上 total
            result=ir.emit(code,"srem i32 "+total+", "+a.modulus); // 求有符号余数，结果记作 result
        } else { // 旧值每轮还要乘一个系数，各项贡献就得分别加权
            WeightedResult rolled=weightedReduction(code,a,carry,terms,reducePairs(code,"or i32",terms)); // 按递推倍率加权，同时返回有效性条件
            ok=rolled.valid; // 取出 rolled.valid，作为条件是否成立
            result=rolled.value; // 取出 rolled.value，作为结果
        } // 这个分支到这里结束
        String next=ir.emit(code,"add i32 "+iv+", "+(reverse?-width:width)); // 把两项加起来，结果记作 next
        String accepted=ir.emit(code,"select i1 "+ok+", i32 "+result+", i32 "+carry); // ok 为真时取 result，否则取 carry
        String consumed=ir.emit(code,"select i1 "+ok+", i32 "+next+", i32 "+iv); // ok 为真时取 next，否则取 iv
        String enough,more; // enough 检查第一组够不够，more 判断下一组还能不能继续
        if (reverse) { // 这里处理按倒序处理的情况
            enough=ir.emit(setup,"icmp sge i32 "+l.start()+", "+(end+distance)); // 判断左边是否大于等于右边
            more=ir.emit(code,"icmp sge i32 "+next+", "+(end+distance)); // 判断左边是否大于等于右边
        } else { // 正向走时，从上界倒推最后一个能容下整组的起点
            String limit=ir.emit(setup,"sub i32 "+l.limit()+", "+distance); // 计算循环边界减 distance，结果记作 limit
            if (start!=null) enough=ir.emit(setup,"icmp sge i32 "+l.limit()+", "+(start+distance)); // 若 start 已经有值，就判断左边是否大于等于右边
            else { // 起点不确定时，在运行时同时检查上下界
                String wide=ir.emit(setup,"icmp sge i32 "+l.limit()+", "+distance); // 判断左边是否大于等于右边
                String safe=ir.emit(setup,"icmp ule i32 "+l.start()+", "+limit); // 按无符号数判断左边是否小于等于右边
                enough=ir.emit(setup,"and i1 "+wide+", "+safe); // 所有条件都成立才通过
            } // 这个分支到这里结束
            more=ir.emit(code,"icmp sle i32 "+next+", "+limit); // 判断 next 是否小于等于 limit
        } // 另一种情况也处理完毕
        if (base==null) { // 这里处理 base 还没确定的情况
            String valid=ir.emit(setup,"icmp ult i32 "+seed+", "+a.modulus); // 按无符号数判断左边是否小于右边
            enough=ir.emit(setup,"and i1 "+enough+", "+valid); // 所有条件都成立才通过
        } // 这个分支到这里结束
        String repeat=ir.emit(code,"and i1 "+ok+", "+more); // 所有条件都成立才通过
        code.add("br i1 "+repeat+", label %"+group.name+", label %"+fallback.name); // 条件为真就去 group，否则去 fallback
        int pos=0; // 把位置设为 0
        for (String name:l.initial().keySet()) { // 逐个检查循环头里需要从上一轮传过来的值
            boolean counter=name.equals(l.index()); // 记下 name 和循环下标是否相同
            String in=counter?next:result, out=counter?consumed:accepted; // 下标和累积值分别选择试算结果，以及检查通过后真正接收的结果
            code.add(pos,state.get(name)+" = phi i32 [ "+l.initial().get(name)+", %"+l.before().name+" ], [ "+in+", %"+group.name+" ]"); // 把初次进入和回跳时的值合到一起
            if (!fallback.lines.get(pos).startsWith(fastNames.get(name)+" = phi ")) throw new IllegalStateException(); // 检查合流时各个输入的来源
            fallback.lines.set(pos,fallback.lines.get(pos)+", [ "+out+", %"+group.name+" ]"); // 把改写后的内容放回回退路径的指令的对应位置
            pos++; // 把位置加一
        } // 对 name 的处理结束，继续看下一项
        l.before().lines.remove(l.before().lines.size()-1); // 移除 l.before() 的旧终结指令，为新跳转留位置
        l.before().lines.addAll(setup); // 把进入循环前要做的准备接到 l.before() 块
        l.before().lines.add("br i1 "+enough+", label %"+group.name+", label %"+fallback.name); // 条件为真就去 group，否则去 fallback
        blocks.put(group.name,group); // 把 group 按标签加入块表
        return true; // 返回真，表示这个条件成立
    } // deferRemainder 处理完毕

    private String applyAffine(BasicBlock block,String x,String a,String b,String mod,boolean narrow, // 应用一次仿射函数，按需扩宽位数并取余
                               Map<String,Span> bounds) { // 把新推导出的变量范围记入 bounds，给后续优化使用
        List<String> lines=block.lines; // 取出 block 中待处理的指令列表
        if (mod==null || narrow) { // 这里处理 mod 还没确定或标记 narrow 为真的情况
            String product=ir.emit(lines,"mul i32 "+x+", "+a); // 让 x 乘以 a
            String sum=ir.emit(lines,"add i32 "+product+", "+b); // 让 product 加上 b
            if (mod==null) return sum; // mod 还没确定时，返回 sum
            long d=constant(mod); // 检查 mod 能否直接读成整数常量
            bounds.put(sum,new Span(0,d*(d-1))); // 记下 sum 的取值范围，供后续判断使用
            return ir.emit(lines,"srem i32 "+sum+", "+mod); // 取 sum 除以 mod 的余数，返回结果名
        } // 上面的情况会直接返回，其余情况继续往下判断
        String wx=ir.emit(lines,"zext i32 "+x+" to i64"); // 高位补零，把 x 从 i32 转为 i64
        String wa=ir.emit(lines,"zext i32 "+a+" to i64"); // 高位补零，把 a 从 i32 转为 i64
        String wb=ir.emit(lines,"zext i32 "+b+" to i64"); // 高位补零，把 b 从 i32 转为 i64
        String wd=ir.emit(lines,"zext i32 "+mod+" to i64"); // 高位补零，把 mod 从 i32 转为 i64
        String product=ir.emit(lines,"mul i64 "+wx+", "+wa); // 让 wx 乘以 wa
        String sum=ir.emit(lines,"add i64 "+product+", "+wb); // 让 product 加上 wb
        String rem=ir.emit(lines,"urem i64 "+sum+", "+wd); // 按无符号数取 sum 除以 wd 的余数
        return ir.emit(lines,"trunc i64 "+rem+" to i32"); // 只保留低位，把 rem 从 i64 转为 i32
    } // applyAffine 处理完毕

    private boolean composePowers(Map<String,BasicBlock> blocks, Loop l,BasicBlock fallback,Map<String,Span> bounds) { // 例如一次更新是 2*x+3，两次就是 4*x+9。先组合公式，再作用到当前值上
        AffinePower plan=AffinePower.match(l.index(),l.initial(),l.next(),l.instructions()); // 从循环初值、更新和指令中匹配仿射递推
        Integer start=constant(l.start()), end=constant(l.limit()); // 分别尝试把这几个操作数解析成常量，不能确定时保留 null
        if (plan==null || start==null || start<0 || start>Integer.MAX_VALUE-16 || (end!=null && end<start+16)) return false; // 检查结果是否会超出整数范围，有一项不合要求就返回假
        String a=plan.multiplier(), b=plan.offset(), s=l.initial().get(plan.key()), mod=plan.modulus(); // 从每轮先乘 a 再加 b 的公式里，取出两个参数和初始值
        Integer d=mod==null?null:constant(mod); // 检查 mod 能否直接读成整数常量，条件不符就留空
        if (d!=null && d<=1) return false; // 如果 d 已经有值且 d 不超过 1，就返回假
        boolean narrow=d!=null && d<=46340; // 判断 d 已经有值且 d 不超过 46340
        List<String> pre=new ArrayList<>(); // 新建 pre 列表，按处理顺序存放结果
        String valid=ir.emit(pre,"icmp sge i32 "+l.limit()+", "+(start+16)); // 判断左边是否大于等于右边
        if (mod!=null) { // 这里处理 mod 已经有值的情况
            String positive=ir.emit(pre,"icmp sgt i32 "+mod+", 1"); // 判断 mod 是否大于 1
            valid=ir.emit(pre,"and i1 "+valid+", "+positive); // 所有条件都成立才通过
            for (String val:List.of(a,b,s)) { // 逐个处理这几个候选项
                String test=ir.emit(pre,(narrow || val.equals(s))?"icmp ult i32 "+val+", "+mod:"icmp sge i32 "+val+", 0"); // 按无符号数判断 val 是否小于 0
                valid=ir.emit(pre,"and i1 "+valid+", "+test); // 所有条件都成立才通过
            } // 对 val 的处理结束，继续看下一项
            if (!narrow) { // 这里处理标记 narrow 为假的情况
                String wa=ir.emit(pre,"zext i32 "+a+" to i64"); // 高位补零，把 a 从 i32 转为 i64
                String wb=ir.emit(pre,"zext i32 "+b+" to i64"); // 高位补零，把 b 从 i32 转为 i64
                String wd=ir.emit(pre,"zext i32 "+mod+" to i64"); // 高位补零，把 mod 从 i32 转为 i64
                String max=ir.emit(pre,"sub i64 "+wd+", 1"); // 用 wd 减去 1
                String top=ir.emit(pre,"mul i64 "+wa+", "+max); // 让 wa 乘以 max
                String worst=ir.emit(pre,"add i64 "+top+", "+wb); // 让 top 加上 wb
                String fits=ir.emit(pre,"icmp ule i64 "+worst+", "+Integer.MAX_VALUE); // 按无符号数判断左边是否小于等于右边
                valid=ir.emit(pre,"and i1 "+valid+", "+fits); // 所有条件都成立才通过
            } // 这个分支到这里结束
        } // 这个分支到这里结束
        BasicBlock power=new BasicBlock("p6pow"+ir.nextOptimized++); // 新建保存 power 路径指令的基本块
        String answer=s; // 把 s 作为结果
        if (end!=null && end-start<=128) { // 这里处理 end 已经有值且 end-start 不超过 128 的情况
            String scale=a, bias=b; // 先拿一轮的倍数和偏移，后面逐次合并成两轮、四轮
            for (int n=end-start;n>0;n>>>=1) { // 逐位查看二进制，处理完最低位就把数右移
                if ((n&1)!=0) answer=applyAffine(power,answer,scale,bias,mod,narrow,bounds); // 若 n&1 不为零，就应用一次仿射函数，按需扩宽位数并取余
                if (n>1) { // 这里处理 n 大于 1 的情况
                    bias=applyAffine(power,bias,scale,bias,mod,narrow,bounds); // 应用一次仿射函数，按需扩宽位数并取余
                    scale=applyAffine(power,scale,scale,"0",mod,narrow,bounds); // 应用一次仿射函数，按需扩宽位数并取余
                } // 这个分支到这里结束
            } // 本轮处理完，更新 n 再检查循环条件
            power.lines.add("br label %"+l.head().name); // 让当前块直接跳到循环头
        } else { // 次数未知或较多时，生成一段运行时按二进制拆分次数的循环
            String length=ir.emit(pre,"sub i32 "+l.limit()+", "+start); // 计算循环边界减 start，结果记作 length
            answer=repeatAffine(power,l.before(),l.head(),length,s,a,b,mod,narrow,bounds); // 按次数的二进制位反复平方并累计变换
        } // 这个分支到这里结束
        l.before().lines.remove(l.before().lines.size()-1); // 移除 l.before() 的旧终结指令，为新跳转留位置
        l.before().lines.addAll(pre); // 把前置块接到 l.before() 块
        l.before().lines.add("br i1 "+valid+", label %"+power.name+", label %"+fallback.name); // 条件为真就去 power，否则去 fallback
        for (int i=0;i<l.initial().size();i++) { // 用 i 逐项遍历循环初值
            String line=l.head().lines.get(i); // 取出循环头的指令中下标为 i 的那一行
            String value=line.startsWith(l.index()+" = ")?l.limit():answer; // 根据条件在循环边界和 answer 中选一个
            l.head().lines.set(i,line+", [ "+value+", %"+power.name+" ]"); // 把改写后的内容放回循环头的指令的对应位置
        } // 本轮处理完，更新 i 再检查循环条件
        blocks.put(power.name,power); // 把 power 按标签加入块表
        return true; // 返回真，表示这个条件成立
    } // composePowers 处理完毕

    String repeatPeriodic(BasicBlock power,BasicBlock from,BasicBlock to,String times, // 将周期重复执行转交给仿射复合逻辑
                          String seed,String a,String b,String modulus) { // seed 是初值，每次乘 a 再加 b，有模数才需要取余
        return repeatAffine(power,from,to,times,seed,a,b,modulus,false,Map.of()); // 按次数的二进制位反复平方并累计变换
    } // repeatPeriodic 处理完毕

    private String repeatAffine(BasicBlock power,BasicBlock from,BasicBlock to,String length, // 按次数的二进制位反复平方并累计变换
                                String s,String a,String b,String mod,boolean narrow,Map<String,Span> bounds) { // narrow 指能否用较窄的整数计算，bounds 用来登记结果范围
        String count=ir.fresh(),state=ir.fresh(),scale=ir.fresh(),bias=ir.fresh(); // 为剩余次数、当前结果、倍数和偏移各分配一个名字
        String proposal=applyAffine(power,state,scale,bias,mod,narrow,bounds); // 应用一次仿射函数，按需扩宽位数并取余
        String low=ir.emit(power.lines,"and i32 "+count+", 1"); // 保留 count 和 1 中同时为 1 的位
        String take=ir.emit(power.lines,"icmp ne i32 "+low+", 0"); // 判断 low 是否不等于 0
        String answer=ir.emit(power.lines,"select i1 "+take+", i32 "+proposal+", i32 "+state); // take 为真时取 proposal，否则取 state
        String nextScale=applyAffine(power,scale,scale,"0",mod,narrow,bounds); // 应用一次仿射函数，按需扩宽位数并取余
        String nextBias=applyAffine(power,bias,scale,bias,mod,narrow,bounds); // 应用一次仿射函数，按需扩宽位数并取余
        String half=ir.emit(power.lines,"lshr i32 "+count+", 1"); // 把 count 右移 1 位，高位补零
        String more=ir.emit(power.lines,"icmp ne i32 "+half+", 0"); // 判断 half 是否不等于 0
        power.lines.add("br i1 "+more+", label %"+power.name+", label %"+to.name); // 条件为真就去 power，否则去 to
        List<String> dest=List.of(count,state,scale,bias), seed=List.of(length,s,a,b), next=List.of(half,answer,nextScale,nextBias); // 按相同顺序排列四个变量和初值，方便逐个生成 phi
        for (int i=0;i<dest.size();i++) // 用 i 逐项遍历目标
            power.lines.add(i,dest.get(i)+" = phi i32 [ "+seed.get(i)+", %"+from.name+" ], [ "+next.get(i)+", %"+power.name+" ]"); // 为每条来边列出对应的值，运行时只取其中一个
        return answer; // 返回结果
    } // repeatAffine 处理完毕

    void reverseModulo(Map<String,BasicBlock> blocks,Loop l,BasicBlock fallback) { // 为下标递减的模递推构造批处理
        Integer end=constant(l.limit()); // 检查循环的终止边界是不是已知整数
        if (end==null || end<0) return; // 如果 end 还没确定或 end 小于 0，就提前返回
        ModularRecurrence.Plan plan=ModularRecurrence.analyze(l.index(),l.initial(),l.next(),l.instructions(),true); // 按指定方向推导系数、批宽和安全界限
        if (plan==null || (long)end+plan.width()+1>=plan.limit()) return; // 检查循环边界和步进条件，有一项不合要求就提前返回
        Integer first=constant(l.start()); // 尝试读出循环起点，不能确定为整数时得到 null
        if (first!=null && (first<=end+plan.width() || first>=plan.limit())) return; // 检查循环边界和步进条件，满足条件时提前返回
        BasicBlock peel=new BasicBlock("p6down"+ir.nextOptimized++), batch=new BasicBlock("p6down"+ir.nextOptimized++); // 为不同的执行路径分别创建基本块
        List<String> setup=l.before().lines; // 取出前置块中待处理的指令列表
        setup.remove(setup.size()-1); // 从 setup 去掉 setup.size()-1
        String enough=ir.emit(setup,"icmp sgt i32 "+l.start()+", "+(end+plan.width())); // 判断左边是否大于右边
        String cap=ir.emit(setup,"icmp slt i32 "+l.start()+", "+plan.limit()); // 判断左边是否小于右边
        String enter=ir.emit(setup,"and i1 "+enough+", "+cap); // 所有条件都成立才通过
        setup.add("br i1 "+enter+", label %"+peel.name+", label %"+fallback.name); // 条件为真就去 peel，否则去 fallback
        Map<String,String> names=new LinkedHashMap<>(l.initial()); // 复制循环初值，后面的修改只影响这份副本
        for (String line:l.instructions()) { // 按原顺序检查循环体里的每条计算指令
            names.put(line.substring(0,line.indexOf(" = ")),ir.fresh()); // 为这份副本中的结果分配新名字，避免和原定义冲突
            peel.lines.add(renameValues(line,names)); // 复制这条指令，同时换成当前路径的新名字
        } // 对 line 的处理结束，继续看下一项
        Map<String,String> state=new LinkedHashMap<>(), after=new LinkedHashMap<>(); // 分别记录本轮各状态的值、更新后的值
        Set<String> guarded=new LinkedHashSet<>(plan.guarded()); // 复制 plan.guarded()，后面的修改只影响这份副本
        for (String key:l.initial().keySet()) { // 逐个检查循环头里需要从上一轮传过来的值
            state.put(key,ir.fresh()); // 把 key 对应的值更新为新的临时名
            if (!key.equals(l.index())) guarded.add(names.get(l.next().get(key))); // 若 key 与循环下标不同，就收集已经保护的项，留给后面统一处理
        } // 对 key 的处理结束，继续看下一项
        String valid=null; // 暂时还没有找到方案是否有效
        for (String value:guarded) { // 从已经保护的项中逐个取出 value
            String small=ir.emit(peel.lines,"icmp ult i32 "+value+", "+plan.modulus()); // 按无符号数判断左边是否小于右边
            valid=valid==null?small:ir.emit(peel.lines,"and i1 "+valid+", "+small); // 根据条件决定是否所有条件都成立才通过
        } // 对 value 的处理结束，继续看下一项
        peel.lines.add("br i1 "+valid+", label %"+batch.name+", label %"+fallback.name); // 条件为真就去 batch，否则去 fallback
        for (var output:plan.outputs().entrySet()) // 逐项取出 plan.outputs() 里的键和对应的值
            after.put(output.getKey(),emitForm(batch.lines,plan,state,output.getValue(),l.index())); // 把这次算出的值记到 after，后面用同一名字就能取到
        String next=ir.emit(batch.lines,"sub i32 "+state.get(l.index())+", "+plan.width()); // 用左边的值减去右边的值，结果记作 next
        after.put(l.index(),next); // 把循环下标对应的值更新为 next
        String more=ir.emit(batch.lines,"icmp sge i32 "+next+", "+(end+plan.width())); // 判断左边是否大于等于右边
        batch.lines.add("br i1 "+more+", label %"+batch.name+", label %"+fallback.name); // 条件为真就去 batch，否则去 fallback
        int pos=0; // 把位置设为 0
        for (String key:l.initial().keySet()) { // 逐个检查循环头里需要从上一轮传过来的值
            String edges="[ "+names.get(l.next().get(key))+", %"+peel.name+" ], [ "+after.get(key)+", %"+batch.name+" ]"; // 把各部分拼成 edges 所需的文本
            batch.lines.add(pos,state.get(key)+" = phi i32 "+edges); // 为每条来边列出对应的值，运行时只取其中一个
            fallback.lines.set(pos,fallback.lines.get(pos)+", "+edges); // 把改写后的内容放回回退路径的指令的对应位置
            pos++; // 把位置加一
        } // 对 key 的处理结束，继续看下一项
        blocks.put(peel.name,peel); // 把 peel 按标签加入块表
        blocks.put(batch.name,batch); // 把 batch 按标签加入块表
        widenTransfer(blocks,l,plan,peel,batch,true); // 将已有的传递计划多次倍增以覆盖更长区段
    } // reverseModulo 处理完毕

    void combineModularSteps(Map<String,BasicBlock> blocks, Loop l, BasicBlock fallback, // 有取模时还得证明中间结果的范围允许这样合并
                                     Map<String,String> fastNames,Map<String,Span> bounds) { // 传入展开后使用的变量名和已知范围
        ModularRecurrence.Plan plan=ModularRecurrence.analyze(l.index(),l.initial(),l.next(),l.instructions()); // 使用默认的正向下标分析
        if (plan==null) { // 这里处理 plan 还没确定的情况
            if (composePowers(blocks,l,fallback,bounds)) return; // 如果 composePowers 的检查通过，就提前返回
            expandObservedRecurrence(blocks,l,fallback,fastNames,bounds); // 展开仍需提供各步中间结果的递推
            return; // 提前结束当前方法
        } // 上面的情况会直接返回，其余情况继续往下判断
        Integer end=constant(l.limit()); // 检查循环的终止边界是不是已知整数
        int start=constant(l.start()); // 尝试读出循环起点，不能确定为整数时得到 null
        if (end!=null && (end>plan.limit() || (long)end-start<plan.width())) return; // 检查循环边界和步进条件，满足条件时提前返回
        boolean dynamic=false; // 把 dynamic 标为假
        for (String value:l.initial().values()) if (constant(value)==null) dynamic=true; // 逐个取出 l.initial() 里保存的内容
        if (dynamic && (long)start+plan.width()<plan.limit() // 检查循环边界和步进条件
                && (end==null || (long)end-start>plan.width())) { // 不确定终点或轮数多过一整组时，再考虑这条路径
            BasicBlock peeled=new BasicBlock("p6first"+ir.nextOptimized++); // 新建保存 peeled 路径指令的基本块
            Map<String,String> names=new LinkedHashMap<>(l.initial()); // 复制循环初值，后面的修改只影响这份副本
            for (String line:l.instructions()) { // 按原顺序检查循环体里的每条计算指令
                String dst=line.substring(0,line.indexOf(" = ")); // 取等号左侧定义的结果名
                names.put(dst,ir.fresh()); // 为这份副本中的结果分配新名字，避免和原定义冲突
                peeled.lines.add(renameValues(line,names)); // 复制这条指令，同时换成当前路径的新名字
            } // 对 line 的处理结束，继续看下一项
            Map<String,String> seeded=new LinkedHashMap<>(); // 建表记录已有初值的项
            for (String name:l.initial().keySet()) // 逐个检查循环头里需要从上一轮传过来的值
                seeded.put(name,name.equals(l.index()) ? Integer.toString(start+1) : names.get(l.next().get(name))); // 记下已有初值的项，按 name 查找
            ModularRecurrence.Plan shifted=ModularRecurrence.analyze(l.index(),seeded,l.next(),l.instructions()); // 使用默认的正向下标分析
            if (shifted!=null) { // 这里处理 shifted 已经有值的情况
                List<String> before=l.before().lines; // 取出前置块中待处理的指令列表
                before.remove(before.size()-1); // 从 before 去掉 before.size()-1
                String enough=ir.emit(before,"icmp sge i32 "+l.limit()+", "+(start+1+plan.width())); // 判断左边是否大于等于右边
                before.add("br i1 "+enough+", label %"+peeled.name+", label %"+fallback.name); // 条件为真就去 peeled，否则去 fallback
                int pos=0; // 把位置设为 0
                for (String value:seeded.values()) { // 逐个取出 seeded 里保存的内容
                    fallback.lines.set(pos,fallback.lines.get(pos)+", [ "+value+", %"+peeled.name+" ]"); // 把改写后的内容放回回退路径的指令的对应位置
                    pos++; // 把位置加一
                } // 对 value 的处理结束，继续看下一项
                peeled.lines.add("br label %"+fallback.name); // 让当前块直接跳到 fallback
                blocks.put(peeled.name,peeled); // 把 peeled 按标签加入块表
                l=new Loop(peeled,l.head(),l.body(),seeded,l.next(),l.index(),l.limit()); // 把入口、头、体和跨轮状态装在一起，方便后面分析
                start++; // 把起点加一
                plan=shifted; // 把 shifted 作为当前的 plan
            } // 这个分支到这里结束
        } // 这个分支到这里结束
        List<String> setup=l.before().lines; // 取出前置块中待处理的指令列表
        setup.remove(setup.size()-1); // 从 setup 去掉 setup.size()-1
        String enter=ir.emit(setup,"icmp sge i32 "+l.limit()+", "+(start+plan.width())); // 判断左边是否大于等于右边
        if (plan.limit()<Integer.MAX_VALUE) { // 这里处理 plan 的上界小于整数上限的情况
            String safe=ir.emit(setup,"icmp sle i32 "+l.limit()+", "+plan.limit()); // 判断左边是否小于等于右边
            enter=ir.emit(setup,"and i1 "+enter+", "+safe); // 所有条件都成立才通过
        } // 这个分支到这里结束
        for (String external:plan.guarded()) { // 从 plan.guarded() 中逐个取出 external
            String small=ir.emit(setup,"icmp ult i32 "+external+", "+plan.modulus()); // 按无符号数判断左边是否小于右边
            enter=ir.emit(setup,"and i1 "+enter+", "+small); // 所有条件都成立才通过
        } // 对 external 的处理结束，继续看下一项
        BasicBlock batch=new BasicBlock("p6mod"+ir.nextOptimized++); // 新建处理一整组的基本块
        Map<String,String> state=new LinkedHashMap<>(), after=new LinkedHashMap<>(); // 分别记录本轮各状态的值、更新后的值
        for (String name:l.initial().keySet()) state.put(name,ir.fresh()); // 逐个检查循环头里需要从上一轮传过来的值，把 name 对应的值更新为新的临时名
        for (var output:plan.outputs().entrySet()) // 逐项取出 plan.outputs() 里的键和对应的值
            after.put(output.getKey(),emitForm(batch.lines,plan,state,output.getValue(),l.index())); // 把这次算出的值记到 after，后面用同一名字就能取到
        String next=ir.emit(batch.lines,"add i32 "+state.get(l.index())+", "+plan.width()); // 把两项加起来，结果记作 next
        after.put(l.index(),next); // 把循环下标对应的值更新为 next
        finishBatch(blocks,l,fallback,fastNames,batch,enter,plan.width(),state,after); // 连接批处理入口、回边和原标量循环
        widenTransfer(blocks,l,plan,l.before(),batch,false); // 将已有的传递计划多次倍增以覆盖更长区段
    } // combineModularSteps 处理完毕

    private void widenTransfer(Map<String,BasicBlock> blocks,Loop l,ModularRecurrence.Plan plan, // 将已有的传递计划多次倍增以覆盖更长区段
                               BasicBlock from,BasicBlock batch,boolean reverse) { // 从 from 出发接到整组执行的块，reverse 指明下标方向
        int origin=constant(reverse?l.limit():l.start()); // 检查这个操作数能否直接读成整数常量
        Integer stop=constant(reverse?l.start():l.limit()); // 检查这个操作数能否直接读成整数常量
        long extent=257L*plan.width(); // 用 257L 乘以 plan.width()
        if (origin+extent>=plan.limit() || (stop!=null && (long)stop-origin<extent)) return; // 检查循环边界和步进条件，有一项不合要求就提前返回
        ModularRecurrence.Plan wide=plan; // 把 plan 作为扩宽后的值
        for (int i=0;i<8;i++) wide=wide.doubled(l.index(),reverse); // 从 0 开始，用 i 依次处理 8 项
        BasicBlock gate=new BasicBlock("p6route"+ir.nextOptimized++), loop=new BasicBlock("p6wide"+ir.nextOptimized++); // 为不同的执行路径分别创建基本块
        Map<String,String> seeds=new LinkedHashMap<>(), state=new LinkedHashMap<>(), next=new LinkedHashMap<>(); // 分别记录各个状态的起始值、本轮各状态的值、下一轮使用的值
        int pos=0; // 把位置设为 0
        for (String name:l.initial().keySet()) { // 逐个检查循环头里需要从上一轮传过来的值
            seeds.put(name,edgeValue(batch.lines.get(pos++),from.name)); // 记下各个状态的起始值，按 name 查找
            state.put(name,ir.fresh()); // 把 name 对应的值更新为新的临时名
        } // 对 name 的处理结束，继续看下一项
        String limit=reverse?Long.toString(origin+extent):ir.emit(gate.lines,"sub i32 "+l.limit()+", "+extent); // 根据条件决定是否用左边的值减去右边的值
        String test=reverse?"icmp sge i32 ":"icmp sle i32 "; // 按倒序处理时取 “icmp sge i32”，否则取 “icmp sle i32”
        String enter=ir.emit(gate.lines,test+seeds.get(l.index())+", "+limit); // 按选定的运算生成一条 IR，把结果名存入 enter
        String edge=", label %"+loop.name+", label %"+batch.name; // 把各部分拼成来边
        gate.lines.add("br i1 "+enter+edge); // 按条件把控制流接到真、假两个目标
        for (var row:wide.outputs().entrySet()) // 逐项取出 wide.outputs() 里的键和对应的值
            next.put(row.getKey(),emitForm(loop.lines,wide,state,row.getValue(),l.index())); // 把这次算出的值记到 next，后面用同一名字就能取到
        String iv=ir.emit(loop.lines,(reverse?"sub":"add")+" i32 "+state.get(l.index())+", "+wide.width()); // 向前或向后移动一整组，下次从新的下标开始
        next.put(l.index(),iv); // 把循环下标对应的值更新为 iv
        String again=ir.emit(loop.lines,test+iv+", "+limit); // 按选定的运算生成一条 IR，把结果名存入 again
        loop.lines.add("br i1 "+again+edge); // 按条件把控制流接到真、假两个目标
        pos=0; // 把位置设为 0
        for (String name:l.initial().keySet()) { // 逐个检查循环头里需要从上一轮传过来的值
            String back=", [ "+next.get(name)+", %"+loop.name+" ]"; // 把各部分拼成 back 所需的文本
            loop.lines.add(pos,state.get(name)+" = phi i32 [ "+seeds.get(name)+", %"+gate.name+" ]"+back); // 为每条来边列出对应的值，运行时只取其中一个
            String old=batch.lines.get(pos); // 取出整批计算的指令中下标为 pos 的那一行
            batch.lines.set(pos,old.replace(", %"+from.name+" ]",", %"+gate.name+" ]")+back); // 更新这条指令中已改变的名字或跳转目标
            pos++; // 把位置加一
        } // 对 name 的处理结束，继续看下一项
        from.lines.set(from.lines.size()-1,renameValues(terminator(from),Map.of("%"+batch.name,"%"+gate.name))); // 修改原指令引用的名字，保持定义和使用一致
        blocks.put(gate.name,gate); // 把 gate 按标签加入块表
        blocks.put(loop.name,loop); // 把 loop 按标签加入块表
    } // widenTransfer 处理完毕

    private void finishBatch(Map<String,BasicBlock> blocks, Loop l, BasicBlock fallback, Map<String,String> fastNames, // 连接批处理入口、回边和原标量循环
                             BasicBlock batch, String enter, int width, Map<String,String> state, Map<String,String> after) { // 把进入条件和组宽交给生成代码的步骤，并记录各变量的新名字
        List<String> setup=l.before().lines; // 取出前置块中待处理的指令列表
        String last=ir.emit(setup,"sub i32 "+l.limit()+", "+width); // 计算循环边界减 width，结果记作 last
        setup.add(enter==null ? "br label %"+batch.name : "br i1 "+enter+", label %"+batch.name+", label %"+fallback.name); // 让当前块直接跳到 batch
        String next=after.get(l.index()); // 查找更新后的值，用循环下标定位
        String repeat=ir.emit(batch.lines,"icmp sle i32 "+next+", "+last); // 判断 next 是否小于等于 last
        batch.lines.add("br i1 "+repeat+", label %"+batch.name+", label %"+fallback.name); // 条件为真就去 batch，否则去 fallback
        int pos=0; // 把位置设为 0
        for (String name:l.initial().keySet()) { // 逐个检查循环头里需要从上一轮传过来的值
            String incoming=", [ "+after.get(name)+", %"+batch.name+" ]"; // 把各部分拼成 incoming 所需的文本
            batch.lines.add(pos,state.get(name)+" = phi i32 [ "+l.initial().get(name)+", %"+l.before().name+" ]"+incoming); // 把初次进入和回跳时的值合到一起
            String original=fallback.lines.get(pos); // 取出回退路径的指令中下标为 pos 的那一行
            if (!original.startsWith(fastNames.get(name)+" = phi ")) throw new IllegalStateException(); // 检查合流时各个输入的来源
            fallback.lines.set(pos,original+incoming); // 把改写后的内容放回回退路径的指令的对应位置
            pos++; // 把位置加一
        } // 对 name 的处理结束，继续看下一项
        blocks.put(batch.name,batch); // 把 batch 按标签加入块表
    } // finishBatch 处理完毕

} // Recurrences 的定义到这里结束

record AffinePower(String key,String multiplier,String offset,String modulus) { // 保存仿射递推的状态名、倍率、偏移和模数
    static AffinePower match(String index, Map<String,String> initial, Map<String,String> next,List<String> lines) { // 从循环初值、更新和指令中匹配仿射递推
        if (initial.size()!=2 || lines.size()>5) return null; // 如果从循环外传入的初值的数量不等于 2 或指令的数量大于 5，就返回 null
        String key=null; // 暂时还没有找到查找键
        for (String name:initial.keySet()) if (!name.equals(index)) key=name; // 依次检查从循环外传入的初值中登记的名字
        if (key==null || initial.get(key).equals("undef")) return null; // 检查所需信息是否齐全，有一项不合要求就返回 null
        Map<String,String[]> defs=new HashMap<>(); // 建表记录每个名字对应的定义
        for (String line:lines) { // 逐行扫描这段指令
            int eq=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            if (eq<0) return null; // 如果这行没有定义新值，就返回 null
            String name=line.substring(0,eq); // 取等号左侧定义的结果名
            Matcher m=IR.BINARY.matcher(line.substring(eq+3)); // 用 IR.BINARY 匹配这段指令文本
            if (!m.matches()) return null; // 如果没有匹配到模式 m，就返回 null
            String op=m.group(1); // 取第 1 组内容作为运算符
            if (op.equals("sdiv") || (op.equals("srem") && !name.equals(next.get(key)))) return null; // 检查取余的输入和用途，有一项不合要求就返回 null
            defs.put(name,new String[]{op,m.group(2),m.group(3)}); // 按结果名记住生成它的指令，方便稍后反查
        } // 对 line 的处理结束，继续看下一项
        String at=next.get(key),mod=null,scale="1",bias="0"; // 从回传值倒着追，先假设没有取余，旧值乘 1 再加 0
        String[] expr=defs.get(at); // 找到生成 at 的那条指令
        if (expr==null) return null; // expr 还没确定时，返回 null
        if (expr[0].equals("srem")) { // 这里处理操作是 srem 的情况
            mod=expr[2]; // 右操作数就是取余用的除数
            if (!invariant(mod,defs,initial)) return null; // 如果 invariant 的检查未通过，就返回 null
            at=expr[1]; // 沿左操作数回到取余之前的表达式
            expr=defs.get(at); // 找到生成 at 的那条指令
        } // 这个分支到这里结束
        if (expr!=null && expr[0].equals("add")) { // 这里处理 expr 已经有值且操作是 add 的情况
            int i=invariant(expr[2],defs,initial)?2:1; // invariant 的检查通过时取 2，否则取 1
            bias=expr[i]; // 循环里不会变的那一项充当公式里的固定偏移
            at=expr[3-i]; // 继续追另一项，看它是否由旧值乘上系数得到
            expr=defs.get(at); // 找到生成 at 的那条指令
        } // 这个分支到这里结束
        if (expr!=null && expr[0].equals("mul")) { // 这里处理 expr 已经有值且操作是 mul 的情况
            int i=expr[1].equals(key)?1:2; // expr[1] 与 key 相同时取 1，否则取 2
            at=expr[i]; // 沿原变量所在的一侧继续往回找
            scale=expr[3-i]; // 乘号另一侧就是旧值每轮要乘的倍数
        } else if (expr!=null && expr[0].equals("shl")) { // 这里处理 expr 已经有值且操作是 shl 的情况
            Integer k=IR.constant(expr[2]); // 检查 expr[2] 能否直接读成整数常量
            if (k==null || k<0 || k>30) return null; // 如果 k 还没确定或 k 小于 0 或 k 大于 30，就返回 null
            at=expr[1]; // 取左移前的值，移位数会换算成乘数
            scale=Integer.toString(1<<k); // 把 Integer 转成文本，方便拼到 IR 里
        } // 这个分支到这里结束
        if (!at.equals(key) || !invariant(scale,defs,initial) || !invariant(bias,defs,initial)) return null; // 出现“at 与 key 不同”等情况之一就不再尝试，返回 null
        return new AffinePower(key,scale,bias,mod); // 把各项信息合成 AffinePower 返回
    } // match 处理完毕

    private static boolean invariant(String v,Map<String,String[]> defs,Map<String,String> initial) { // 检查候选操作数是否在循环中保持不变
        return !v.equals("undef") && !defs.containsKey(v) && !initial.containsKey(v); // 检查所需名字是否已经登记
    } // invariant 处理完毕
} // AffinePower 的定义到这里结束

final class ModularRecurrence { // 为多个相关状态构造取模传递计划
    record Plan(int modulus, int width, int limit, List<String> symbols, // 记录模数、步数、受保护符号和输出系数
                Set<String> guarded, Map<String,long[]> outputs) { // guarded 记录需要检查的量，outputs 按变量保存系数表
        Plan doubled(String index,boolean reverse) { // 将传递计划与自身复合，步数翻倍
            Map<String,long[]> squared=new LinkedHashMap<>(); // 建表记录平方后的值
            int n=symbols.size(); // 统计符号信息的数量
            long shift=(reverse?modulus-width%modulus:width%modulus); // 按“按倒序处理”的判断结果选择移位量的取值
            for (var output:outputs.entrySet()) { // 逐项取出 outputs 里的键和对应的值
                long[] a=output.getValue(), row=new long[n+1]; // 取出已有的系数表，多留最后一格存常数
                row[n]=a[n]; // 先把已有的常数项带到新的计算式中
                for (int i=0;i<n;i++) { // 循环变量 i 从 0 开始，i 小于 n 时继续
                    if (a[i]==0) continue; // 如果 a[i] 为零，就跳过这一项
                    String symbol=symbols.get(i); // 查找符号信息，用 i 定位
                    long[] b=outputs.get(symbol); // 从 outputs 中查 symbol 对应的值
                    if (b==null) { // 这里处理 b 还没确定的情况
                        row[i]=(row[i]+a[i])%modulus; // 用 row[i]+a[i] 除以 modulus 取余数
                        if (index.equals(symbol)) row[n]=(row[n]+shift*a[i])%modulus; // 满足“index 与 symbol 相同”时才更新 row[n]
                    } else for (int j=0;j<=n;j++) row[j]=(row[j]+a[i]*b[j])%modulus; // 循环变量 j 从 0 开始，j 不超过 n 时继续
                } // 本轮处理完，更新 i 再检查循环条件
                squared.put(output.getKey(),row); // 记下平方后的值，按 output 的键查找
            } // 对 output 的处理结束，继续看下一项
            return new Plan(modulus,2*width,limit,symbols,guarded,squared); // 把各项信息合成 Plan 返回
        } // doubled 处理完毕
    } // Plan 的定义到这里结束

    private record Op(String dst, String code, String left, String right) {} // 保存参与分析的运算信息

    private final String index; // 保存控制循环前进的下标变量名
    private final int start; // 保存第一次执行时的下标
    private final int modulus; // 保存这些递推公式共用的模数
    private final List<Op> ops = new ArrayList<>(); // 准备存放涉及的运算
    private final List<String> symbols = new ArrayList<>(); // 准备存放符号信息
    private final Set<String> guarded = new LinkedHashSet<>(); // 用集合记录已经保护的项
    private int period = 1; // 把周期设为 1

    private ModularRecurrence(String index, int start, int modulus) { // 初始化待分析的状态和表达式信息
        this.index = index; // 把传入的下标保存在当前对象中
        this.start = start; // 把传入的起点保存在当前对象中
        this.modulus = modulus; // 把传入的模数保存在当前对象中
    } // 构造完成，后面可以使用这个对象

    static Plan analyze(String index, Map<String,String> initial, Map<String,String> next, // 使用默认的正向下标分析
                        List<String> instructions) { // 传入循环体指令，按默认的正向顺序尝试识别
        return analyze(index,initial,next,instructions,false); // 按指定方向推导系数、批宽和安全界限
    } // analyze 处理完毕

    static Plan analyze(String index, Map<String,String> initial, Map<String,String> next, // 按指定方向推导系数、批宽和安全界限
                        List<String> instructions,boolean reverse) { // 指明是否倒着执行，这会影响允许的下标更新方式
        Integer start = reverse ? Integer.valueOf(0) : IR.constant(initial.get(index)); // 按“按倒序处理”的判断结果选择起点的取值
        if (start == null || start < 0 || initial.size()<2 || initial.size()>6 || instructions.size()>32) return null; // 检查数量和结构限制，有一项不合要求就返回 null
        Map<String,Op> ops = new LinkedHashMap<>(); // 建表记录涉及的运算
        for (String line : instructions) { // 从 instructions 中逐个取出 line
            int at = line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            if (at < 0) return null; // 如果这行没有定义新值，就返回 null
            Matcher m = IR.BINARY.matcher(line.substring(at+3)); // 用 IR.BINARY 匹配这段指令文本
            if (!m.matches()) return null; // 如果没有匹配到模式 m，就返回 null
            String dst = line.substring(0,at); // 取等号左侧定义的结果名
            ops.put(dst,new Op(dst,m.group(1),m.group(2),m.group(3))); // 记下涉及的运算，按 dst 查找
        } // 对 line 的处理结束，继续看下一项
        int d = 0; // 把 d 设为 0
        for (String name : initial.keySet()) { // 依次检查从循环外传入的初值中登记的名字
            if (name.equals(index)) continue; // 如果 name 与 index 相同，就跳过这一项
            Op out = ops.get(next.get(name)); // 查找涉及的运算
            if (out == null || !out.code.equals("srem")) return null; // 如果 out 还没确定或操作不是 srem，就返回 null
            Integer mod = IR.constant(out.right); // 检查 out.right 能否直接读成整数常量
            if (mod == null || mod <= 1 || (d != 0 && d != mod)) return null; // 如果 mod 还没确定或 mod 不超过 1 或 d 不为零且 d 不等于 mod，就返回 null
            d = mod; // 把 mod 作为当前的 d
        } // 对 name 的处理结束，继续看下一项
        ModularRecurrence r = new ModularRecurrence(index,start,d); // 为多个相关状态构造取模传递计划
        r.ops.addAll(ops.values()); // 将 ops.values() 一起加入 r.ops
        r.symbols.addAll(initial.keySet()); // 将 initial.keySet() 一起加入 r.symbols
        for (String name : initial.keySet()) // 依次检查从循环外传入的初值中登记的名字
            if (!reverse && !name.equals(index) && !r.guard(initial.get(name))) return null; // 正向循环要验证其他变量的初值，无法保证范围就放弃
        for (Op op : r.ops) { // 从 r.ops 中逐个取出 op
            for (String x : List.of(op.left,op.right)) { // 逐个处理这几个候选项
                if (ops.containsKey(x) || r.symbols.contains(x)) continue; // 如果 ops 中有 x 或 r.symbols 中有 x，就跳过这一项
                Integer value = IR.constant(x); // 检查 x 能否直接读成整数常量
                if (value != null) { // 这里处理 value 已经有值的情况
                    if (value < 0) return null; // 如果 value 小于 0，就返回 null
                } else { // 不是常量时，需要把这个外部值登记为计算所需的输入
                    if (!r.guard(x)) return null; // 如果 guard 的检查未通过，就返回 null
                    r.symbols.add(x); // 把 x 加入 r.symbols
                } // 这个分支到这里结束
            } // 对 x 的处理结束，继续看下一项
            Integer right = IR.constant(op.right); // 检查 op.right 能否直接读成整数常量
            switch (op.code) { // 分运算符检查能否继续用系数表表示结果
                case "add" -> {} // 加法可以直接把对应位置的系数相加
                case "sub" -> { // 这里只接受倒序循环的下标减一
                    if (!reverse || !op.dst.equals(next.get(index)) || !op.left.equals(index) // 确认是倒序循环，而且这条指令确实在更新下标自己
                            || !"1".equals(op.right)) return null; // 没有找到合适的结果，交给调用者尝试其他办法
                } // 结束按不同情况选择处理方式
                case "mul" -> { if (right==null && IR.constant(op.left)==null) return null; } // 乘法至少有一边要是常数，才能直接放大各项的系数
                case "shl" -> { if (right==null || right>30) return null; } // 左移的位数必须已知，最多移 30 位
                case "srem" -> { // 取余还要检查除数能否纳入这组递推规律
                    if (right==null || right<1) return null; // 如果 right 还没确定或 right 小于 1，就返回 null
                    if (right!=d && (reverse || !op.left.equals(index) || !r.includePeriod(right))) return null; // 模数不同只接受正向下标取余，还要把新周期合进公共周期
                } // 结束按不同情况选择处理方式
                default -> { return null; } // 其他运算无法表示成这套公式，停止匹配
            } // 结束按不同情况选择处理方式
        } // 对 op 的处理结束，继续看下一项
        if (r.symbols.size()>10) return null; // 如果 r.symbols 的数量大于 10，就返回 null
        int width = reverse ? 32 : r.period * ((64 + r.period - 1)/r.period); // 按“按倒序处理”的判断结果选择每批处理的项数的取值
        if ((long)width * ops.size() * r.symbols.size()>250000) return null; // 检查数量和结构限制，满足条件时不再尝试，返回 null
        int cap = Integer.MAX_VALUE; // 先用类型的极值初始化 cap，方便后面比较
        while (cap>width && !r.fits(cap)) cap >>>= 1; // 只要 cap 大于 width 且 fits 的检查未通过就继续下一步
        if ((long)start+width>cap) return null; // 如果(long)start+width 大于 cap，就返回 null
        return new Plan(d,width,cap,r.symbols,r.guarded,r.compose(next,width)); // 把各项信息合成 Plan 返回
    } // analyze 处理完毕

    private boolean guard(String value) { // 验证常量范围或登记运行时待检查的量
        Integer n = IR.constant(value); // 检查 value 能否直接读成整数常量
        if (n!=null) return n>=0 && n<modulus; // 如果 n 已经有值，就返回 n>=0 && n<modulus
        if (!value.startsWith("%")) return false; // 如果 value 不是局部名字，就返回假
        guarded.add(value); // 把 value 记入已经保护的项的集合
        return true; // 返回真，表示这个条件成立
    } // guard 处理完毕

    private boolean includePeriod(int divisor) { // 合入新的周期约束
        int x=period, y=divisor; // 取已有周期和新除数，准备求它们的最大公约数
        while (y!=0) { int t=x%y; x=y; y=t; } // 只要 y 不为零就继续下一步
        long lcm=(long)(period/x)*divisor; // 用 period/x 乘以 divisor
        if (lcm>4096) return false; // 如果 lcm 大于 4096，就返回假
        period=(int)lcm; // 把 lcm 作为周期
        return true; // 返回真，表示这个条件成立
    } // includePeriod 处理完毕

    private long upper(Map<String,Long> ranges, String value) { // 估计表达式在给定范围内的上界
        Long high=ranges.get(value); // 查询 value 已经推算出的上下界
        if (high!=null) return high; // 如果 high 已经有值，就返回 high
        Integer n=IR.constant(value); // 检查 value 能否直接读成整数常量
        return n==null ? Long.MAX_VALUE : n; // n 还没确定时取 long 上限，否则取 n
    } // upper 处理完毕

    private boolean fits(int cap) { // 检查中间计算是否容纳在允许的数值范围
        Map<String,Long> ranges=new LinkedHashMap<>(); // 建表记录各个值的范围
        for (String symbol:symbols) ranges.put(symbol,symbol.equals(index) ? cap-1L : modulus-1L); // 从符号信息中逐个取出 symbol，记下 symbol 的取值范围，供后续判断使用
        for (Op op:ops) { // 从涉及的运算中逐个取出 op
            long a=upper(ranges,op.left), b=upper(ranges,op.right); // 分别查左右两项能取到的最大值
            if (a>Integer.MAX_VALUE || b>Integer.MAX_VALUE) return false; // 如果 a 大于整数上限或 b 大于整数上限，就返回假
            long high=switch (op.code) { // 根据 op.code 选择高位的计算方式
                case "mul" -> a*b; // 前面已经限制为非负数，两个上界相乘就是乘积的上界
                case "add" -> a+b; // 和最大不会超过两个上界之和
                case "sub" -> a-1; // 前面只允许 i 减一，且进入时 i 大于非负下界
                case "shl" -> a<<b; // 移位数已知，把上界也左移相同位数
                case "srem" -> Math.min(a,b-1); // 余数不超过原数，也一定比正除数小
                default -> Long.MAX_VALUE; // 无法推断时按最大 long 处理，让后面的安全检查拦下它
            }; // 结束按不同情况选择处理方式
            if (high>Integer.MAX_VALUE) return false; // 如果 high 大于整数上限，就返回假
            ranges.put(op.dst,high); // 记下 op.dst 的取值范围，供后续判断使用
        } // 对 op 的处理结束，继续看下一项
        return true; // 返回真，表示这个条件成立
    } // fits 处理完毕

    private long[] literal(long n) { // 将字面量编码成系数表示
        long[] a=new long[symbols.size()+1]; // 准备数组 a，按位置保存各项结果
        a[symbols.size()]=n%modulus; // 用 n 除以 modulus 取余数
        return a; // 返回 a，供调用者继续使用
    } // literal 处理完毕

    private long[] value(Map<String,long[]> forms, String x) { // 获取符号或常量的系数表示
        long[] a=forms.get(x); // 查找表达式的组成，用 x 定位
        return a!=null ? a : literal(IR.constant(x)); // 按“a 已经有值”的判断结果选择结果的取值
    } // value 处理完毕

    private Map<String,long[]> compose(Map<String,String> next, int width) { // 按指令组合输入表达式的系数
        Map<String,long[]> forms=new LinkedHashMap<>(); // 建表记录表达式的组成
        for (int i=0;i<symbols.size();i++) { // 用 i 逐项遍历符号信息
            long[] unit=literal(0); // 将字面量编码成系数表示
            unit[i]=1; // 把 unit[i] 设为 1
            forms.put(symbols.get(i),unit); // 记下表达式的组成，按 symbols[i] 查找
        } // 本轮处理完，更新 i 再检查循环条件
        Map<String,long[]> state=new LinkedHashMap<>(); // 建表记录本轮各状态的值
        for (int lane=0;lane<width;lane++) { // 循环变量 lane 从 0 开始，lane 小于 width 时继续
            for (Op op:ops) { // 从涉及的运算中逐个取出 op
                long[] a=value(forms,op.left); // 获取符号或常量的系数表示
                long[] result; // 准备存结果的各项系数以及最后一格常数
                if (op.code.equals("srem")) { // 这里处理操作是 srem 的情况
                    int divisor=IR.constant(op.right); // 试着取得常量除数，不能确定就返回 null
                    result=divisor==modulus ? a : literal(((long)start+lane)%divisor); // 同一模数下沿用原式，其他模数则直接算出这一轮下标的余数
                } else if (op.code.equals("add") || op.code.equals("sub")) { // 这里处理操作是 add 或操作是 sub 的情况
                    long[] b=value(forms,op.right); // 获取符号或常量的系数表示
                    result=literal(0); // 将字面量编码成系数表示
                    for (int i=0;i<a.length;i++) result[i]=op.code.equals("add")?(a[i]+b[i])%modulus: // 用下标 i 遍历 a 的各项
                            (a[i]+modulus-b[i])%modulus; // 先加一个模数再相减，避免出现负的系数余数
                } else { // 剩下的是常数乘法或左移，逐项放大系数
                    Integer scale=IR.constant(op.right); // 检查 op.right 能否直接读成整数常量
                    if (scale==null) { // 这里处理 scale 还没确定的情况
                        scale=IR.constant(op.left); // 检查 op.left 能否直接读成整数常量
                        a=value(forms,op.right); // 获取符号或常量的系数表示
                    } // 这个分支到这里结束
                    if (op.code.equals("shl")) scale=1<<scale; // 若操作是 shl，就把 1 左移 scale 位
                    result=literal(0); // 将字面量编码成系数表示
                    for (int i=0;i<a.length;i++) result[i]=(a[i]*scale)%modulus; // 用下标 i 遍历 a 的各项
                } // 这个分支到这里结束
                forms.put(op.dst,result); // 记下表达式的组成，按 op.dst 查找
            } // 对 op 的处理结束，继续看下一项
            for (String key:next.keySet()) state.put(key,forms.get(next.get(key))); // 依次检查下一轮使用的值中登记的名字，把这次算出的值记到 state，后面用同一名字就能取到
            forms.putAll(state); // 把 state 合并进 forms
        } // 本轮处理完，更新 lane 再检查循环条件
        state.remove(index); // 从 state 去掉 index
        return state; // 返回本轮各状态的值
    } // compose 处理完毕
} // ModularRecurrence 的定义到这里结束

record IndexedRecurrence(String state,long a,long b,long c,int period,int modulus,int cap,int width, // 表示带下标项的单状态递推及其限制
                         String variable) { // 用 variable 记住这条更新关系对应哪个循环变量
    private record Form(long x,long i,long c,int period) { // 表示状态项、下标项和常量项组成的形式
        Form scale(long k) { // 将各项按给定正整数放大
            if (k<1 || k>Integer.MAX_VALUE) return null; // 如果 k 小于 1 或 k 大于整数上限，就返回 null
            return checked(x*k,i*k,c*k,period); // 检查系数边界，返回可表示的形式
        } // scale 处理完毕
        Form add(Form other) { // 将两个相容的线性形式相加
            if (other==null || (i!=0 && other.i!=0 && period!=other.period)) return null; // 检查周期长度是否合适，有一项不合要求就返回 null
            return checked(x+other.x,i+other.i,c+other.c,i==0?other.period:period); // 检查系数边界，返回可表示的形式
        } // add 处理完毕
        static Form checked(long x,long i,long c,int period) { // 检查系数边界，返回可表示的形式
            if (x>Integer.MAX_VALUE || i>Integer.MAX_VALUE || c>Integer.MAX_VALUE) return null; // 如果 x 大于整数上限或 i 大于整数上限或 c 大于整数上限，就返回 null
            return new Form(x,i,c,period); // 把各项信息合成 Form 返回
        } // checked 处理完毕
    } // Form 的定义到这里结束

    private static Form form(Map<String,Form> env,String operand) { // 将变量或整数解析成线性形式
        Integer k=IR.constant(operand); // 检查 operand 能否直接读成整数常量
        return k!=null && k>=0 ? new Form(0,0,k,0) : env.get(operand); // 根据条件在 new Form(0,0,k,0) 和 env[operand] 中选一个
    } // form 处理完毕

    static IndexedRecurrence analyze(String index,Map<String,String> initial,Map<String,String> next, // 解析更新式，求出系数、周期和可用批宽
                                     List<String> body,int start) { // 从给定的初始下标出发，沿循环体找出每轮如何更新
        Set<String> varying=new HashSet<>(initial.keySet()); // 复制 initial.keySet()，后面的修改只影响这份副本
        for (String line:body) { // 逐行扫描函数体
            int at=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            if (at>=0) varying.add(line.substring(0,at)); // 若这行定义了新值，就收集随循环变化的值，留给后面统一处理
        } // 对 line 的处理结束，继续看下一项
        for (String key:initial.keySet()) { // 依次检查从循环外传入的初值中登记的名字
            if (key.equals(index) || initial.get(key).equals("undef")) continue; // 出现“key 与 index 相同”等情况之一就跳到下一轮
            Map<String,Form> env=new HashMap<>(); // 建表记录变量当前对应的值
            env.put(key,new Form(1,0,0,0)); // 把 key 对应的值更新为 new Form(1,0,0,0)
            env.put(index,new Form(0,1,0,0)); // 把这次算出的值记到 env，后面用同一名字就能取到
            for (String line:body) { // 逐行扫描函数体
                int at=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
                if (at<0) continue; // 没有等号就没有新的定义，继续看下一条
                Matcher op=IR.BINARY.matcher(line.substring(at+3)); // 用 IR.BINARY 匹配这段指令文本
                if (!op.matches()) continue; // 如果没有匹配到模式 op，就跳过这一项
                String dest=line.substring(0,at); // 取等号左侧定义的结果名
                Form left=form(env,op.group(2)),right=form(env,op.group(3)), result=null; // 取出左右两边已经推导出的公式，准备合成新的结果
                Integer k=IR.constant(op.group(3)); // 检查 op 匹配出的第 3 项能否直接读成整数常量
                if (left==null) continue; // left 还没确定时，跳过这一项
                String variable=null; // 先用 null 表示 variable 还没确定
                if (op.group(1).equals("srem") && k==null && dest.equals(next.get(key)) && left.x>0) { // 检查运算类型和操作数
                    variable=op.group(3); // 取第 3 组内容存入 variable
                    if (!variable.startsWith("%") || varying.contains(variable)) continue; // 如果 variable 不是局部名字或 varying 中有 variable，就跳过这一项
                    long budget=Integer.MAX_VALUE-left.c; // 用整数上限减去 left.c，算出剩余预算
                    if (left.period>0) budget-=left.i*(left.period-1L); // 若 left.period 大于 0，就从剩余的额度中扣除本次用量
                    else if (left.i>0) budget/=2; // 若 left.i 大于 0，就更新
                    if (budget<left.x) continue; // 如果 budget 小于 left.x，就跳过这一项
                    k=(int)Math.min(1L<<19,1+budget/left.x); // 取较小值，结果记作 k
                } else if (right==null) continue; // right 还没确定时，跳过这一项
                switch (op.group(1)) { // 按运算符判断能否把两项合并为一个简单公式
                    case "add" -> result=left.add(right); // 加法把同类项的系数和固定偏移分别相加
                    case "mul" -> { // 乘法只在有常数因子时才方便合并
                        if (k!=null) result=left.scale(k); // 若 k 已经有值，就将各项按给定正整数放大
                        else if (left.x==0 && left.i==0) result=right.scale(left.c); // 若 left.x 为零且 left.i 为零，就将各项按给定正整数放大
                    } // 结束按不同情况选择处理方式
                    case "shl" -> { if (k!=null && k>=0 && k<=30) result=left.scale(1L<<k); } // 已知左移 0 到 30 位时，把它转换成乘以 2 的相应次幂
                    case "srem" -> { // 遇到取余时，检查是否形成了重复的下标或递推更新
                        if (k==null || k<2) continue; // 如果 k 还没确定或 k 小于 2，就跳过这一项
                        if (op.group(2).equals(index)) { // 这里处理 op 匹配出的第 2 项与 index 相同的情况
                            env.put(dest,new Form(0,1,0,k)); // 把 dest 对应的值更新为 new Form(0,1,0,k)
                            continue; // 跳过本轮剩下的代码，继续下一轮
                        } // 这个分支到这里结束
                        if (!dest.equals(next.get(key)) || left.x==0 // 检查所需信息是否齐全
                                || (variable==null && (left.i==0 || (k&(k-1))==0))) continue; // 跳过本轮剩下的代码，继续下一轮
                        Integer seed=IR.constant(initial.get(key)); // 检查 initial[key] 能否直接读成整数常量
                        if (seed!=null && (seed<0 || seed>=k)) continue; // 如果 seed 已经有值且 seed 小于 0 或 seed 至少为 k，就跳过这一项
                        long base=left.x*(k-1L)+left.c; // 用 left.x*(k-1L) 加上 left.c
                        if (base>Integer.MAX_VALUE) continue; // 如果 base 大于整数上限，就跳过这一项
                        long maxIndex=left.i==0 ? Integer.MAX_VALUE : // 按“left.i 为零”的判断结果选择 maxIndex 的取值
                                Math.min((Integer.MAX_VALUE-base)/left.i,Long.MAX_VALUE/k/(k-1L)-k); // 同时考虑原来的 i32 计算和合并时的 long 运算，取较小上界
                        int period=left.period,width=8; // 取出重复周期，先尝试每组处理 8 轮
                        int cap=(int)Math.min(Integer.MAX_VALUE,maxIndex+1); // 取较小值，结果记作 cap
                        if (period!=0) { // 这里处理 period 不为零的情况
                            if (period<4 || start%period!=0 || period-1L>maxIndex) continue; // 检查周期长度是否合适，有一项不合要求就跳到下一轮
                            cap=Integer.MAX_VALUE; // 先用类型的极值初始化 cap，方便后面比较
                            width=Math.min(period,8); // 取较小值，确定每批处理的项数
                            for (int w=width-1;w>=5;w--) // 用 w 从后往前检查，先看后面的结果再找前面的来源
                                if (period%w<period%width) width=w; // 若 period%w 小于 period%width，就把 w 作为每批处理的项数
                        } // 这个分支到这里结束
                        if ((long)start+width>cap) continue; // 如果(long)start+width 大于 cap，就跳过这一项
                        return new IndexedRecurrence(key,left.x,left.i,left.c,period,k,cap,width,variable); // 把各项信息合成 IndexedRecurrence 返回
                    } // 结束按不同情况选择处理方式
                } // 结束按不同情况选择处理方式
                if (result!=null) env.put(dest,result); // 若 result 已经有值，就把 dest 对应的值更新为 result
            } // 对 line 的处理结束，继续看下一项
        } // 对 key 的处理结束，继续看下一项
        return null; // 没有找到合适的结果，交给调用者尝试其他办法
    } // analyze 处理完毕
} // IndexedRecurrence 的定义到这里结束
