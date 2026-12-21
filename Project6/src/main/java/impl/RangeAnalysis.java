package impl; // 和其他优化类放在同一个包，方便共享类和方法

import java.util.*; // 引入存指令、查名字和去重用的集合
import java.util.regex.*; // 用正则从 IR 文本中提取操作数和标签
import static impl.IR.*; // 直接使用 IR 里的类型、指令匹配规则和图操作


final class RangeAnalysis { // 沿着定义和来边推算上下界，无法保证时就按完整的整数范围处理
    private final Optimizer ir; // 保存共享的优化器，生成临时名和调用其他优化时用它
    RangeAnalysis(Optimizer ir) { this.ir = ir; } // 连接全局区间表与优化器

    private Span selectedRange(Map<String,Span> known,Map<String,String> expr,String rhs,int depth) { // 将比较信息带入 select 的两侧求区间
        Matcher pick=CHOICE.matcher(rhs); // 尝试匹配整数 select
        if (depth==0 || !pick.matches()) return Span.infer(known,rhs); // 如果 depth 为零或没有匹配到整数 select，就提前返回
        Matcher cmp=COMPARE.matcher(expr.getOrDefault(pick.group(1),"")); // 尝试提取比较方式和左右两个操作数
        if (!cmp.matches() || !cmp.group(1).startsWith("s") || !cmp.group(2).startsWith("%")) // 检查整数比较的格式和操作数，有一项不合要求就提前返回
            return Span.infer(known,rhs); // 推导算术、phi、select 和零扩展的区间
        Integer k=constant(cmp.group(3)); // 检查右操作数能否直接读成整数常量
        if (k==null) return Span.infer(known,rhs); // k 还没确定时，提前返回
        String input=cmp.group(2),op=cmp.group(1); // 从匹配结果中分别取出左操作数、比较方式
        boolean lower=op.startsWith("sl"); // slt 和 sle 这两种比较都给左边的值提供上界
        long split=k.longValue()+((op.equals("sle") || op.equals("sgt"))?1L:0L); // 把各部分拼成分界位置
        Span previous=known.get(input), original=Span.get(known,input), answer=null; // 先保留原有范围，接下来只在当前条件成立时临时收紧
        try { // 在临时假设下推理，结束时无论成功与否都要恢复原表
            for (int i=2;i<=3;i++) { // 循环变量 i 从 2 开始，i 不超过 3 时继续
                long lo=original.lo(), hi=original.hi(); // 从原来的上下界开始，再叠加本条分支给出的限制
                if ((i==2)==lower) hi=Math.min(hi,split-1); // 若 i==2 等于 lower，就取较小值，确定上界
                else lo=Math.max(lo,split); // 取较大值，确定下界
                if (lo>hi) continue; // 如果 lo 大于 hi，就跳过这一项
                known.put(input,new Span(lo,hi)); // 记下 input 的取值范围，供后续判断使用
                String value=pick.group(i), definition=expr.getOrDefault(value,""); // 取出 select 当前这一侧的值并查找它的定义
                Span range=Span.get(known,value); // 查询 known 的范围，常量本身就是上下界
                if (definition.startsWith("select i1 ") || BINARY.matcher(definition).matches()) { // 检查整数二元运算的格式和操作数
                    Span branch=selectedRange(known,expr,definition,depth-1); // 将比较信息带入 select 的两侧求区间
                    long left=Math.max(branch.lo(),range.lo()), right=Math.min(branch.hi(),range.hi()); // 两个限制要同时成立，所以下界取大、上界取小
                    if (left<=right) range=new Span(left,right); // 若 left 不超过 right，就用 left 和 right 确定范围两端
                } // 这个分支到这里结束
                answer=answer==null?range:answer.union(range); // 按“answer 还没确定”的判断结果选择结果的取值
            } // 本轮处理完，更新 i 再检查循环条件
        } finally { // 离开这条路径前，把临时假设撤销
            if (previous==null) known.remove(input); // 若 previous 还没确定时，从 known 去掉 input
            else known.put(input,previous); // 记下 input 的取值范围，供后续判断使用
        } // 范围表已经恢复，其他分支不会受这次假设影响
        return answer==null?Span.FULL:answer; // answer 还没确定时取 Span.FULL，否则取 answer
    } // selectedRange 处理完毕

    private static final Pattern GLOBAL_ARRAY=Pattern.compile("(@global\\.\\w+) = global (\\[\\d+ x i32\\]) zeroinitializer"); // 定义正则，后面用来识别全局数组
    private static final Pattern ARRAY_USE=Pattern.compile("%[\\w.$]+|@global\\.\\w+"); // 定义正则，后面用来识别数组引用

    void boundGlobalArrays(String[] module) { // 在模块范围分析全局数组可存储的值
        ir.globalRanges.clear(); // 清空 ir.globalRanges，避免沿用上次的记录
        Map<String,String> arrays=new LinkedHashMap<>(); // 建表记录数组信息
        for (String line:module) { // 从 module 中逐个取出 line
            Matcher decl=GLOBAL_ARRAY.matcher(line); // 尝试匹配全局数组
            if (decl.matches()) arrays.put(decl.group(1),decl.group(2)); // 若匹配到全局数组，就记下数组信息
        } // 对 line 的处理结束，继续看下一项
        if (arrays.isEmpty()) return; // 如果数组信息为空，就提前返回
        BasicBlock code=new BasicBlock("module"); // 新建保存 code 路径指令的基本块
        for (String line:module) if (line.startsWith("  ")) code.lines.add(line.trim()); // 从 module 中逐个取出 line
        arrayRanges(arrays,List.of(code),true,Map.of()); // 汇总指针归属、存入区间和读取结果
    } // boundGlobalArrays 处理完毕

    Map<String,Span> countedRanges(Map<String,BasicBlock> blocks) { // 从计数循环的起点和比较中推导下标范围
        Map<String,Span> facts=new LinkedHashMap<>(); // 建表记录已知的取值范围
        for (BasicBlock head:blocks.values()) { // 依次把每个基本块当成候选循环头
            if (head.predecessors.size()!=2 || head.lines.size()<3) continue; // 如果循环头的前驱并非恰好 2 个或循环头的指令数少于 3，就跳过这一项
            Matcher br=COND.matcher(terminator(head)); // 尝试提取分支条件以及真、假两个去向
            if (!br.matches() || br.group(2).equals(br.group(3))) continue; // 如果没有匹配到条件跳转或真分支标签与假分支标签相同，就跳过这一项
            BasicBlock body=blocks.get(br.group(2)); // 找到条件成立时会进入的块
            if (body==head || body.predecessors.size()!=1 || !head.predecessors.contains(body) // 检查块的前驱和跳转关系
                    || !terminator(body).equals("br label %"+head.name)) continue; // 跳过本轮剩下的代码，继续下一轮
            BasicBlock before=head.predecessors.get(head.predecessors.get(0)==body?1:0); // 取出对应的前驱，检查从哪里进入当前块
            if (before==head || before==body) continue; // 如果 before 等于 head 或 before 等于 body，就跳过这一项
            String cmp=head.lines.get(head.lines.size()-2); // 取倒数第二行，也就是末尾跳转之前的指令
            if (!cmp.startsWith(br.group(1)+" = ")) continue; // 检查匹配到的操作数是否符合要求，满足条件时跳到下一轮
            Matcher m=COMPARE.matcher(cmp.substring(cmp.indexOf(" = ")+3)); // 尝试提取比较方式和左右两个操作数
            if (!m.matches()) continue; // 如果没有匹配到整数比较，就跳过这一项
            Integer limit=constant(m.group(3)); // 检查右操作数能否直接读成整数常量
            if (limit==null) continue; // limit 还没确定时，跳过这一项
            String index=m.group(2),pred=m.group(1); // 从匹配结果中分别取出左操作数、比较方式
            int step=switch(pred) { case "slt","sle" -> 1; case "sgt","sge" -> -1; default -> 0; }; // 根据 pred 选择每轮的步长的计算方式
            if (step==0) continue; // 如果 step 为零，就跳过这一项
            long end=limit.longValue()+(pred.endsWith("e")?step:0); // 把各部分拼成终点
            if (end<Integer.MIN_VALUE || end>Integer.MAX_VALUE) continue; // 如果 end 小于整数下限或 end 大于整数上限，就跳过这一项
            for (String line:head.lines) { // 逐行检查循环头的指令
                if (!line.startsWith(index+" = phi i32 ")) continue; // 检查合流时各个输入的来源，满足条件时跳到下一轮
                String a=edgeValue(line,before.name),b=edgeValue(line,body.name); // 从 phi 分别读出初值和循环体计算出的下一轮值
                if (a==null || b==null || constant(a)==null) break; // 如果 a 还没确定或 b 还没确定或 a 的整数值还没确定时，停止这次查找
                int start=constant(a); // 检查 a 能否直接读成整数常量
                if (body.lines.contains(b+" = add i32 "+index+", "+step) // 检查步长和循环方向
                        || body.lines.contains(b+" = sub i32 "+index+", "+(-step))) // 加上负步长也可能写成减法，这里同时识别两种写法
                    facts.put(index,new Span(Math.min(start,end),Math.max(start,end))); // 记下 index 的取值范围，供后续判断使用
                break; // 退出这层循环，不再检查后面的项
            } // 对 line 的处理结束，继续看下一项
        } // 对 head 的处理结束，继续看下一项
        return facts; // 返回已知的取值范围
    } // countedRanges 处理完毕

    void boundArrayLoads(Map<String,BasicBlock> blocks,Map<String,Span> indices) { // 为能追踪来源的数组读取补充区间
        ir.privateLoads.clear(); // 清空 ir.privateLoads，避免沿用上次的记录
        Map<String,String> arrays=new LinkedHashMap<>(); // 建表记录数组信息
        for (String line:blocks.get("entry").lines) { // 逐行检查这一段指令
            Matcher decl=LOCAL_ARRAY.matcher(line); // 尝试匹配局部数组
            if (decl.matches()) arrays.put(decl.group(1),decl.group(2)); // 若匹配到局部数组，就记下数组信息
        } // 对 line 的处理结束，继续看下一项
        if (arrays.isEmpty() && ir.globalRanges.isEmpty()) return; // 如果数组信息为空且 ir.globalRanges 为空，就提前返回
        arrayRanges(arrays,blocks.values(),false,indices); // 汇总指针归属、存入区间和读取结果
    } // boundArrayLoads 处理完毕

    private void proveArraySigns(Set<String> arrays,Map<String,String> owner, // 对候选数组进一步验证非负性等符号条件
                                 Map<String,String> reads,Map<String,Span> stored, // reads 记录读值来源，stored 记录写入时的范围
                                 Collection<BasicBlock> blocks,Map<String,Span> initial) { // 结合块内计算和原有范围，进一步判断读出的数是否可能为负
        Map<String,Span> proposed=new LinkedHashMap<>(); // 建表记录准备尝试的改写
        for (String name:arrays) { // 从数组信息中逐个取出 name
            Span s=stored.get(name); // 从 stored 中查 name 对应的值
            if (s!=null && s.lo()<0 && s.hi()>=0 && !s.equals(Span.FULL)) // 检查取值范围和符号限制
                proposed.put(name,new Span(0,s.hi())); // 记下准备尝试的改写，按 name 查找
        } // 对 name 的处理结束，继续看下一项
        for (int round=0;round<4 && !proposed.isEmpty();round++) { // 最多尝试四轮，所有候选都被排除时就提前停
            Map<String,Span> facts=new LinkedHashMap<>(initial); // 复制从循环外传入的初值，后面的修改只影响这份副本
            for (var r:reads.entrySet()) { // 逐项取出 reads 里的键和对应的值
                String base=r.getValue(); // 取出当前表项中保存的基址
                Span s=proposed.get(base); // 查找准备尝试的改写，用 base 定位
                if (s!=null) facts.put(r.getKey(),s); // 若 s 已经有值，就记下 r 的键的取值范围，供后续判断使用
                else if (arrays.contains(base) && stored.containsKey(base)) // arrays 中有 base 且 stored 中有 base 时，记下 r 的键的取值范围，供后续判断使用
                    facts.put(r.getKey(),stored.get(base).union(new Span(0,0))); // 记下 r 的键的取值范围，供后续判断使用
            } // 对 r 的处理结束，继续看下一项
            Set<String> rejected=new HashSet<>(); // 用集合记录已经排除的候选项
            for (BasicBlock b:blocks) for (String line:b.lines) { // 逐块逐行检查函数里的指令
                int at=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
                if (at>=0) { // 这里处理这行定义了新值的情况
                    String key=line.substring(0,at); // 取等号左侧定义的结果名
                    if (!facts.containsKey(key)) facts.put(key,Span.infer(facts,line.substring(at+3))); // 若 facts 中没有 key，就记下 key 的取值范围，供后续判断使用
                    continue; // 跳过本轮剩下的代码，继续下一轮
                } // 这个分支到这里结束
                Matcher store=WRITE32.matcher(line); // 尝试匹配整数写入
                if (!store.matches()) continue; // 如果没有匹配到整数写入，就跳过这一项
                String base=owner.get(store.group(2)); // 查找每项所属的对象，用目标地址定位
                Span goal=proposed.get(base); // 查找准备尝试的改写，用 base 定位
                if (goal==null) continue; // goal 还没确定时，跳过这一项
                Span value=Span.get(facts,store.group(1)); // 查询 facts 的范围，常量本身就是上下界
                if (value.lo()<goal.lo() || value.hi()>goal.hi()) rejected.add(base); // 检查取值范围和符号限制，符合条件时把 base 记入已经排除的候选项的集合
            } // 对 line 的处理结束，继续看下一项
            if (rejected.isEmpty()) { // 这里处理已经排除的候选项为空的情况
                stored.putAll(proposed); // 把 proposed 合并进 stored
                return; // 提前结束当前方法
            } // 上面的情况会直接返回，其余情况继续往下判断
            proposed.keySet().removeAll(rejected); // 从 proposed.keySet() 中去掉已经排除的那些项
        } // 本轮处理完，更新 round 再检查循环条件
    } // proveArraySigns 处理完毕

    private void arrayRanges(Map<String,String> arrays,Collection<BasicBlock> blocks,boolean module, // 汇总指针归属、存入区间和读取结果
                             Map<String,Span> indices) { // 利用已有下标范围推算数组元素能取到的值
        Map<String,String> owner=new LinkedHashMap<>(); // 建表记录每项所属的对象
        Map<String,Span> values=new LinkedHashMap<>(indices), stored=new LinkedHashMap<>(); // 分别记录当前可用的值、stored
        for (BasicBlock b:blocks) for (String line:b.lines) { // 逐块逐行检查函数里的指令
            int eq=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            if (eq<0) continue; // 没有等号就没有新的定义，继续看下一条
            String name=line.substring(0,eq), rhs=line.substring(eq+3); // 把结果名和定义它的表达式分开
            Matcher gep=ARRAY_GEP.matcher(rhs); // 尝试匹配数组元素寻址
            if (gep.matches() && (gep.group(1).equals(arrays.get(gep.group(2))) || // 检查数组元素寻址的格式和操作数
                    (!module && ir.globalRanges.containsKey(gep.group(2))))) // 分析单个函数时也能沿用全局数组已知的值域
                owner.put(name,gep.group(2)); // 记下每项所属的对象，按 name 查找
            Span value=Span.infer(values,rhs); // 推导算术、phi、select 和零扩展的区间
            if (!value.equals(Span.FULL)) values.putIfAbsent(name,value); // 如果能得到比完整整数范围更小的区间，就记下来，已有结果不覆盖
        } // 对 line 的处理结束，继续看下一项
        if (owner.isEmpty()) return; // 如果每项所属的对象为空，就提前返回
        Map<String,String> reads=new LinkedHashMap<>(); // 建表记录读取信息
        for (BasicBlock b:blocks) for (String line:b.lines) { // 逐块逐行检查函数里的指令
            int eq=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            String rhs=eq<0?line:line.substring(eq+3); // 按“这行没有定义新值”的判断结果选择等号右侧的表达式的取值
            Matcher write=WRITE32.matcher(line), read=READ32.matcher(line); // 分别匹配整数写入和整数读取
            String allowed=eq<0?null:owner.get(line.substring(0,eq)); // 查找每项所属的对象，条件不符就留空
            if (write.matches() && owner.containsKey(write.group(2))) { // 匹配到整数写入且 owner 中有目标地址时进入这个分支
                allowed=write.group(2); // 从匹配结果中取出目标地址
                stored.merge(owner.get(allowed),Span.get(values,write.group(1)),Span::union); // 更新 stored 中的记录，同一个键的结果需要合并
            } else if (read.matches() && owner.containsKey(read.group(2))) { // 匹配到整数读取且 owner 中有读取地址时进入这个分支
                allowed=read.group(2); // 从匹配结果中取出读取地址
                reads.put(read.group(1),owner.get(allowed)); // 记下读取信息，按读出的结果名查找
            } // 这个分支到这里结束
            Matcher use=ARRAY_USE.matcher(rhs); // 尝试匹配数组引用
            while (use.find()) { // 在这条指令里继续查找数组引用
                String operand=use.group(); // 从匹配结果中取出 use 匹配的内容
                if (operand.equals(allowed)) continue; // 如果 operand 与 allowed 相同，就跳过这一项
                arrays.remove(owner.getOrDefault(operand,operand)); // 从 arrays 去掉对应项
            } // 重新检查循环条件，决定是否继续
        } // 对 line 的处理结束，继续看下一项
        proveArraySigns(arrays.keySet(),owner,reads,stored,blocks,indices); // 对候选数组进一步验证非负性等符号条件
        if (module) { // 这里处理标记 module 为真的情况
            for (String base:arrays.keySet()) { // 依次检查数组信息中登记的名字
                Span zero=new Span(0,0), span=stored.getOrDefault(base,zero).union(zero); // 初始为零的单元也可能被读到，所以把 0 纳入范围
                if (!span.equals(Span.FULL)) ir.globalRanges.put(base,span); // 若 span 与 Span.FULL 不同，就记下 base 的取值范围，供后续判断使用
                ir.compact.consider(base,arrays.get(base),span.lo(),span.hi()); // 按数组大小和元素范围筛选候选布局
            } // 对 base 的处理结束，继续看下一项
            return; // 提前结束当前方法
        } // 上面的情况会直接返回，其余情况继续往下判断
        for (var e:arrays.entrySet()) { // 逐项取出 arrays 里的键和对应的值
            Span span=stored.get(e.getKey()); // 从 stored 中查 e 的键对应的值
            if (span!=null) ir.compact.consider(e.getKey(),e.getValue(),Math.min(span.lo(),0),Math.max(span.hi(),0)); // 若 span 已经有值，就按数组大小和元素范围筛选候选布局
        } // 对 e 的处理结束，继续看下一项
        reads.forEach((name,base)->{ // 依次处理 reads 中的每个条目
            if (ir.globalRanges.containsKey(base)) ir.privateLoads.put(name,ir.globalRanges.get(base)); // 若 ir.globalRanges 中有 base，就记下 name 的取值范围，供后续判断使用
            Span possible=stored.get(base); // 从 stored 中查 base 对应的值
            if (arrays.containsKey(base) && possible!=null && !possible.equals(Span.FULL)) // 检查所需名字是否已经登记
                ir.privateLoads.put(name,possible.union(new Span(0,0))); // 记下 name 的取值范围，供后续判断使用
        }); // 这个条目的处理结束
    } // arrayRanges 处理完毕

    void useEdgeConstants(Map<String,BasicBlock> blocks) { // 将一条边上确定的常量用于对应路径
        for (BasicBlock p:blocks.values()) { // 从每个块的末尾判断能否在某条边上确定常量
            Matcher branch=COND.matcher(terminator(p)); // 尝试提取分支条件以及真、假两个去向
            if (!branch.matches() || branch.group(2).equals(branch.group(3))) continue; // 如果没有匹配到条件跳转或真分支标签与假分支标签相同，就跳过这一项
            String prefix=branch.group(1)+" = "; // 把结果名和右侧计算拼成一条新的 IR 指令
            for (String line:p.lines) { // 逐行检查 p 的指令
                if (!line.startsWith(prefix)) continue; // 如果 line 不以 prefix 开头，就跳过这一项
                Matcher m=COMPARE.matcher(line.substring(prefix.length())); // 尝试提取比较方式和左右两个操作数
                if (!m.matches() || !(m.group(1).equals("eq") || m.group(1).equals("ne"))) break; // 检查整数比较的格式和操作数，满足条件时停止这次查找
                boolean left=m.group(2).startsWith("%"); // 比较左侧以 % 开头，就把它当作待推断范围的变量
                String x=m.group(left?2:3),k=m.group(left?3:2); // 从匹配结果中分别取出 m 匹配的内容、m 匹配的内容
                if (!x.startsWith("%") || constant(k)==null) break; // 如果 x 不是局部名字或 k 的整数值还没确定时，停止这次查找
                BasicBlock child=blocks.get(branch.group(m.group(1).equals("eq")?2:3)); // 按跳转目标找后继块
                if (child==null || child==p || child.predecessors.size()!=1 // 检查块的前驱和跳转关系
                        || child.predecessors.get(0)!=p) break; // 退出这层循环，不再检查后面的项
                Map<String,String> value=Map.of(x,k); // 建立这次改写用的对照表
                for (int i=0;i<child.lines.size();i++) { // 用 i 逐项遍历后继块的指令
                    String use=child.lines.get(i); // 取出后继块的指令中下标为 i 的那一行
                    if (!use.contains(x) || use.contains(" = phi ")) continue; // 如果 use 中没有 x 或 use 中有 “= phi”，就跳过这一项
                    int at=use.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
                    if (at>=0) at+=3; // 若这行定义了新值，就累加到 at
                    else at=0; // 把 at 设为 0
                    child.lines.set(i,use.substring(0,at)+renameValues(use.substring(at),value)); // 修改原指令引用的名字，保持定义和使用一致
                } // 本轮处理完，更新 i 再检查循环条件
                break; // 退出这层循环，不再检查后面的项
            } // 对 line 的处理结束，继续看下一项
        } // 对 p 的处理结束，继续看下一项
    } // useEdgeConstants 处理完毕

    void simplifyComparisons(Map<String,BasicBlock> blocks,Map<String,String> aliases,Map<String,Span> facts) { // 对结果已由区间确定的比较记录替换值
        if (facts.isEmpty()) return; // 如果已知的取值范围为空，就提前返回
        int before=aliases.size(); // 统计旧名字对应的替代值的数量
        for (BasicBlock block:blocks.values()) for (String line:block.lines) { // 逐块逐行检查函数里的指令
            int at=line.indexOf(" = icmp "); // 查找“= icmp”首次出现的位置
            if (at<0) continue; // 没有等号就没有新的定义，继续看下一条
            Matcher m=COMPARE.matcher(line.substring(at+3)); // 尝试提取比较方式和左右两个操作数
            if (!m.matches()) continue; // 如果没有匹配到整数比较，就跳过这一项
            Span a=Span.get(facts,m.group(2)), b=Span.get(facts,m.group(3)); // 比较之前先分别查询左右操作数能落在哪个区间
            String answer=switch(m.group(1)) { // 根据比较方式选择结果的计算方式
                case "slt" -> a.hi()<b.lo()?"true":a.lo()>=b.hi()?"false":null; // 左边最大值仍小于右边最小值就一定为真，不能确定则保留比较
                case "sle" -> a.hi()<=b.lo()?"true":a.lo()>b.hi()?"false":null; // 小于等于允许端点相等，要相应调整两端的判断
                case "sgt" -> a.lo()>b.hi()?"true":a.hi()<=b.lo()?"false":null; // 左边最小值都更大时，大于比较一定成立
                case "sge" -> a.lo()>=b.hi()?"true":a.hi()<b.lo()?"false":null; // 大于等于同样要考虑两端相等的情况
                case "eq","ne" -> { // 相等和不等共用下面的区间分析
                    boolean equal=a.lo()==a.hi() && a.lo()==b.lo() && a.hi()==b.hi(); // 只有两个区间都是同一个单点，才能断定必然相等
                    yield equal || a.hi()<b.lo() || b.hi()<a.lo() ? Boolean.toString(equal==m.group(1).equals("eq")) : null; // 必然相等或完全不重叠时，才能给相等或不等比较一个确定答案
                } // 结束按不同情况选择处理方式
                default -> null; // 其他情况暂时无法判断，不替换原条件
            }; // 结束按不同情况选择处理方式
            if (answer!=null) aliases.put(line.substring(0,at),answer); // 若 answer 已经有值，就记住原名字对应的新值，改写后续引用时直接查表
        } // 对 line 的处理结束，继续看下一项
        if (aliases.size()==before) return; // 如果旧名字对应的替代值的数量等于 before，就提前返回
        ir.flow.simplify(blocks.values(),aliases); // 传播替换关系并反复化简直到稳定
        ir.flow.cleanControlFlow(blocks); // 清理冗余跳转与不可保留的控制流结构
        ir.flow.simplify(blocks.values(),aliases); // 传播替换关系并反复化简直到稳定
        ir.flow.eliminateDead(blocks.values()); // 从必须保留的操作追踪依赖并移除死指令
    } // simplifyComparisons 处理完毕

    private static final Pattern LOCAL_ARRAY=Pattern.compile("(%\\w+) = alloca (\\[\\d+ x i32\\])"); // 定义正则，后面用来识别局部数组

    void exitRanges(Map<String,BasicBlock> blocks,Map<String,Span> result) { // 推导循环退出边能够成立的范围
        Map<String,Span> ranges=new LinkedHashMap<>(result); // 复制结果，后面的修改只影响这份副本
        inferBounds(blocks.values(),ranges); // 根据指令右侧和已有区间传播边界
        record Edge(String from,String to,String name) {} // 标识带有特定变量的控制流边
        Map<Edge,Span> refined=new LinkedHashMap<>(); // 建表记录收紧后的范围
        for (BasicBlock head:blocks.values()) { // 依次把每个基本块当成候选循环头
            if (head.predecessors.size()!=2 || !head.lines.get(0).contains(" = phi i32 ")) continue; // 只分析两个前驱且以整数 phi 开头的循环头
            Matcher branch=COND.matcher(terminator(head)); // 尝试提取分支条件以及真、假两个去向
            if (!branch.matches() || branch.group(2).equals(branch.group(3))) continue; // 如果没有匹配到条件跳转或真分支标签与假分支标签相同，就跳过这一项
            for (int j=0;j<2;j++) { // 从 0 开始，用 j 依次处理 2 项
                BasicBlock pred=head.predecessors.get(j); // 取出对应的前驱，检查从哪里进入当前块
                String taken=ir.flow.firstSuccessor(head,pred); // 利用入口已知值推断首次会走的后继
                if (taken==null) continue; // taken 还没确定时，跳过这一项
                String other=head.predecessors.get(1-j).name; // 取出 head.predecessors.get(1-j) 的标签名
                String target=branch.group(taken.equals(branch.group(2))?3:2); // 从匹配结果中取出 branch 匹配的内容
                for (String line:head.lines) { // 逐行检查循环头的指令
                    int at=line.indexOf(" = phi i32 "); // 查找“= phi i32”首次出现的位置
                    if (at<0) break; // 如果这行没有定义新值，就停止这次查找
                    String input=edgeValue(line,other),name=line.substring(0,at); // 取出另一条来边带来的值，并记下 phi 定义的名字
                    if (input==null) continue; // input 还没确定时，跳过这一项
                    Span bound=Span.get(ranges,input); // 查询 ranges 的范围，常量本身就是上下界
                    if (!bound.equals(Span.FULL)) refined.put(new Edge(head.name,target,name),bound); // 若 bound 与 Span.FULL 不同，就记下收紧后的范围
                } // 对 line 的处理结束，继续看下一项
            } // 本轮处理完，更新 j 再检查循环条件
        } // 对 head 的处理结束，继续看下一项
        if (refined.isEmpty()) return; // 如果收紧后的范围为空，就提前返回
        for (BasicBlock dest:blocks.values()) for (String line:dest.lines) { // 逐块逐行检查函数里的指令
            int at=line.indexOf(" = phi i32 "); // 查找“= phi i32”首次出现的位置
            if (at<0) break; // 如果这行没有定义新值，就停止这次查找
            Matcher incoming=INCOMING.matcher(line); // 尝试匹配 phi 的值和来源块
            boolean changed=false; // 开始新一轮，先清掉上次的改动标记
            Span join=null; // 暂时还没有找到汇合块
            while (incoming.find()) { // 在这条指令里继续查找 phi 的值和来源块
                String v=incoming.group(1); // 从匹配结果中取出输入值
                BasicBlock src=blocks.get(incoming.group(2)); // 按跳转目标找来源
                Span edge=refined.get(new Edge(src.name,dest.name,v)); // 查找收紧后的范围
                if (edge==null && src.predecessors.size()==1) // edge 还没确定且来源的前驱正好有 1 个时，查找收紧后的范围
                    edge=refined.get(new Edge(src.predecessors.get(0).name,src.name,v)); // 查找收紧后的范围
                if (edge==null) edge=Span.get(ranges,v); // 若 edge 还没确定时，查询 ranges 的范围，常量本身就是上下界
                else changed=true; // 这轮得到新范围，还得继续传播
                join=join==null?edge:join.union(edge); // join 还没确定时取 edge，否则取 join.union(edge)
            } // 重新检查循环条件，决定是否继续
            if (changed && !join.equals(Span.FULL)) result.put(line.substring(0,at),join); // 若这一轮有改动且 join 与 Span.FULL 不同，就把对应关系存进 result，稍后按键查找
        } // 对 line 的处理结束，继续看下一项
    } // exitRanges 处理完毕

    void inferBounds(Collection<BasicBlock> blocks, Map<String,Span> known) { // 例如能证明 x 落在 0 到 7，就知道 x<8 恒成立，x%8 也等于 x
        Map<String,String> definitions=new LinkedHashMap<>(); // 建表记录每个名字对应的定义
        for (BasicBlock block:blocks) for (String line:block.lines) { // 逐块逐行检查函数里的指令
            int eq=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            if (eq>=0) definitions.put(line.substring(0,eq),line.substring(eq+3)); // 若这行定义了新值，就按结果名记住生成它的指令，方便稍后反查
        } // 对 line 的处理结束，继续看下一项
        for (int i=0;i<4;i++) { // 从 0 开始，用 i 依次处理 4 项
            boolean changed=false; // 开始新一轮，先清掉上次的改动标记
            for (BasicBlock block:blocks) for (String line:block.lines) { // 逐块逐行检查函数里的指令
                int eq=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
                if (eq<0) continue; // 没有等号就没有新的定义，继续看下一条
                String name=line.substring(0,eq); // 取等号左侧定义的结果名
                String rhs=definitions.get(name); // 找到生成 name 的那条指令
                Span a=known.getOrDefault(name,Span.FULL); // 优先查已经确定的范围，查不到就用 Span.FULL
                Span b=rhs.startsWith("select i1 ")?selectedRange(known,definitions,rhs,4):Span.infer(known,rhs); // 遇到 select 就分两路推范围，普通运算直接按运算符推算
                long lo=Math.max(a.lo(),b.lo()), hi=Math.min(a.hi(),b.hi()); // 取新旧范围的交集，只保留两种分析都允许的值
                if (lo<=hi && (lo>a.lo() || hi<a.hi())) { // 这里处理 lo 不超过 hi 且 lo 大于 a 的下界或 hi 小于 a 的上界的情况
                    known.put(name,new Span(lo,hi)); // 记下 name 的取值范围，供后续判断使用
                    changed=true; // 范围更精确了，使用它的下游指令也可能继续收紧
                } // 这个分支到这里结束
            } // 对 line 的处理结束，继续看下一项
            if (!changed) break; // 如果这一轮没有变化，就停止这次查找
        } // 本轮处理完，更新 i 再检查循环条件
    } // inferBounds 处理完毕

    boolean boundPhiChains(Collection<BasicBlock> blocks,Map<String,Span> known) { // 从相互依赖的 phi 输入中求出可用界
        Map<String,List<String>> incoming=new LinkedHashMap<>(); // 建表记录各条来边带来的值
        for (BasicBlock block:blocks) for (String line:block.lines) { // 逐块逐行检查函数里的指令
            int at=line.indexOf(" = phi i32 "); // 查找“= phi i32”首次出现的位置
            if (at<0) break; // 如果这行没有定义新值，就停止这次查找
            List<String> sources=new ArrayList<>(); // 准备存放各个来源
            Matcher m=INCOMING.matcher(line); // 尝试匹配 phi 的值和来源块
            while (m.find()) sources.add(m.group(1)); // 在这条指令里继续查找 phi 的值和来源块
            if (!sources.isEmpty()) incoming.put(line.substring(0,at),sources); // 若各个来源不为空，就记下各条来边带来的值
        } // 对 line 的处理结束，继续看下一项
        boolean changed=false; // 开始新一轮，先清掉上次的改动标记
        for (String name:incoming.keySet()) { // 依次检查各条来边带来的值中登记的名字
            if (known.containsKey(name) || incoming.get(name).stream().noneMatch(incoming::containsKey)) continue; // 检查所需名字是否已经登记，有一项不合要求就跳到下一轮
            Set<String> seen=new HashSet<>(); // 用集合记录已经遇到的项
            Deque<String> todo=new ArrayDeque<>(); // 用 todo 暂存还没处理的项
            todo.push(name); // 先把要追踪的结果放进待办栈
            Span range=null; // 暂时还没有找到取值范围
            while (!todo.isEmpty() && seen.size()<48) { // 只要 todo 不为空且已经遇到的项的数量小于 48 就继续下一步
                String item=todo.pop(); // 从工作栈取出下一项，继续沿依赖往前找
                if (!seen.add(item)) continue; // 如果 item 已经登记过，就跳过这一项
                if (incoming.containsKey(item) && !known.containsKey(item)) { // 这里处理 incoming 中有 item 且 known 中没有 item 的情况
                    todo.addAll(incoming.get(item)); // 将 incoming.get(item) 一起加入 todo
                } else { // 普通计算要继续沿定义寻找它依赖的值
                    Span r=Span.get(known,item); // 查询 known 的范围，常量本身就是上下界
                    range=range==null?r:range.union(r); // range 还没确定时取 r，否则取 range.union(r)
                    if (range.equals(Span.FULL)) break; // 如果 range 与 Span.FULL 相同，就停止这次查找
                } // 这个分支到这里结束
            } // 重新检查循环条件，决定是否继续
            if (todo.isEmpty() && range!=null && !range.equals(Span.FULL)) { // 这里处理 todo 为空且 range 已经有值且 range 与 Span.FULL 不同的情况
                known.put(name,range); // 记下 name 的取值范围，供后续判断使用
                changed=true; // 这条 phi 链给出了更窄的取值范围
            } // 这个分支到这里结束
        } // 对 name 的处理结束，继续看下一项
        return changed; // 返回本轮是否有变化
    } // boundPhiChains 处理完毕

    void refineArithmetic(Map<String,BasicBlock> blocks,Map<String,Span> known) { // 利用分支方向细化路径内的算术改写
        rebuildPredecessors(blocks); // 按当前的跳转目标重新登记每个基本块的前驱
        for (BasicBlock block:blocks.values()) { // 逐块查看条件能否给某个算术运算补充更强的限制
            if (block.predecessors.size()!=1 || block.name.equals("entry")) continue; // 如果当前块的前驱并非恰好 1 个或当前块的标签与 “entry” 相同，就跳过这一项
            BasicBlock pred=block.predecessors.get(0); // 取出第一个前驱，检查从哪里进入当前块
            Matcher branch=COND.matcher(terminator(pred)); // 尝试提取分支条件以及真、假两个去向
            if (pred==block || !branch.matches() || branch.group(2).equals(branch.group(3))) continue; // 如果 pred 等于 block 或没有匹配到条件跳转或真分支标签与假分支标签相同，就跳过这一项
            boolean yes=branch.group(2).equals(block.name); // 记下真分支标签和当前块的标签是否相同
            String prefix=branch.group(1)+" = "; // 把结果名和右侧计算拼成一条新的 IR 指令
            String input=null; // 先用 null 表示 input 还没确定
            Span edge=null; // 暂时还没有找到来边
            for (String line:pred.lines) { // 逐行检查前驱块的指令
                if (!line.startsWith(prefix)) continue; // 如果 line 不以 prefix 开头，就跳过这一项
                Matcher cmp=COMPARE.matcher(line.substring(prefix.length())); // 尝试提取比较方式和左右两个操作数
                if (!cmp.matches()) break; // 如果没有匹配到整数比较，就停止这次查找
                boolean left=cmp.group(2).startsWith("%"); // 判断变量是否在比较的左边，它的位置会影响界限方向
                String x=cmp.group(left?2:3),op=cmp.group(1); // 从匹配结果中分别取出 cmp 匹配的内容、比较方式
                Integer k=constant(cmp.group(left?3:2)); // 检查 cmp 匹配的内容能否直接读成整数常量
                if (k==null || !x.startsWith("%")) break; // 如果 k 还没确定或 x 不是局部名字，就停止这次查找
                long lo=Integer.MIN_VALUE,hi=Integer.MAX_VALUE; // 没有额外约束时先允许整个有符号 i32 范围
                boolean strict=op.endsWith("t"); // 比较符以 t 结尾就是严格大于或小于，不含端点
                if (op.equals("eq") || op.equals("ne")) { // 这里处理 op 与 “eq” 相同或 op 与 “ne” 相同的情况
                    if (yes!=op.equals("eq")) break; // 如果 yes 不等于 op.equals("eq")，就停止这次查找
                    lo=hi=k; // 确定就是常量 k 后，最小值和最大值都等于它
                } else { // 对大小比较要分别考虑左边和右边的取值
                    boolean smaller=op.startsWith("sl")==left; // 结合操作数顺序判断当前值属于较小的那一侧还是较大的一侧
                    long delta=strict==yes?1:0; // strict 等于 yes 时取 1，否则取 0
                    if (smaller==yes) hi=(long)k-delta; // 若 smaller 等于 yes，就用 k 减去 delta，算出上界
                    else lo=(long)k+delta; // 用 k 加上 delta，算出下界
                } // 这个分支到这里结束
                Span before=Span.get(known,x); // 查询 known 的范围，常量本身就是上下界
                lo=Math.max(before.lo(),lo); // 取较大值，确定下界
                hi=Math.min(before.hi(),hi); // 取较小值，确定上界
                if (lo<=hi && (lo>before.lo() || hi<before.hi())) { // 检查取值范围和符号限制
                    input=x; // 把 x 作为当前的 input
                    edge=new Span(lo,hi); // 用 lo 和 hi 确定范围两端
                } // 这个分支到这里结束
                break; // 退出这层循环，不再检查后面的项
            } // 对 line 的处理结束，继续看下一项
            if (edge==null) continue; // edge 还没确定时，跳过这一项
            Map<String,Span> local=new LinkedHashMap<>(); // 用 local 保存对应关系，保留插入顺序
            local.put(input,edge); // 把 input 对应的值更新为 edge
            for (String line:block.lines) { // 逐行检查当前块的指令
                int at=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
                if (at<0) continue; // 没有等号就没有新的定义，继续看下一条
                String rhs=line.substring(at+3),name=line.substring(0,at); // 取出结果名和运算，准备在当前条件下重新推范围
                Matcher op=BINARY.matcher(rhs); // 按整数二元运算的格式匹配，提取运算符和左右两项
                if (!op.matches() || !(local.containsKey(op.group(2)) || local.containsKey(op.group(3)))) continue; // 检查整数二元运算的格式和操作数，有一项不合要求就跳到下一轮
                Span a=local.getOrDefault(op.group(2),Span.get(known,op.group(2))); // 优先查 local，查不到就用对应值的范围
                Span b=local.getOrDefault(op.group(3),Span.get(known,op.group(3))); // 优先查 local，查不到就用对应值的范围
                Map<String,Span> args=new LinkedHashMap<>(); // 建表记录实参对应关系
                args.put(op.group(2),a); // 记下实参对应关系，按左操作数查找
                args.put(op.group(3),b); // 记下实参对应关系，按右操作数查找
                Span value=Span.infer(args,rhs),old=Span.get(known,name); // 同时取得按新条件推算的范围与原来的范围
                long lo=Math.max(old.lo(),value.lo()),hi=Math.min(old.hi(),value.hi()); // 两种条件同时成立，所以保留它们重叠的部分
                if (lo>hi || (lo==old.lo() && hi==old.hi())) continue; // 检查取值范围和符号限制，有一项不合要求就跳到下一轮
                Span narrowed=new Span(lo,hi); // 用 lo 和 hi 确定范围两端
                local.put(name,narrowed); // 把 name 对应的值更新为 narrowed
                known.put(name,narrowed); // 记下 name 的取值范围，供后续判断使用
            } // 对 line 的处理结束，继续看下一项
        } // 对 block 的处理结束，继续看下一项
    } // refineArithmetic 处理完毕

    Map<String,Span> inductionRanges(Loop l,Set<String> guarded) { // 无已有证明时推导归纳变量范围
        return inductionRanges(l,guarded,Map.of()); // 把已证实的区间传入归纳分析
    } // inductionRanges 处理完毕

    private int possibleMax(Loop l,Map<String,String> expr,String value,Set<String> visiting,int depth) { // 递归估计状态值的可能上界，限制搜索深度
        if (depth>8 || value==null) return -1; // 如果 depth 大于 8 或 value 还没确定时，返回 -1
        if (visiting.contains(value)) return 0; // 如果 visiting 中有 value，就返回零
        if (l.next().containsKey(value)) { // 这里处理 l.next() 中有 value 的情况
            if (value.equals(l.index())) return -1; // 如果 value 与循环下标相同，就返回 -1
            visiting.add(value); // 把 value 加入 visiting
            int max=possibleMax(l,expr,l.next().get(value),visiting,depth+1); // 递归估计状态值的可能上界，限制搜索深度
            visiting.remove(value); // 从 visiting 去掉 value
            return max; // 返回最大值
        } // 上面的情况会直接返回，其余情况继续往下判断
        String rhs=expr.getOrDefault(value,""); // 优先查已知表达式，查不到就用空串
        Matcher rem=BINARY.matcher(rhs); // 按整数二元运算的格式匹配，提取运算符和左右两项
        if (rem.matches() && rem.group(1).equals("srem")) { // 匹配到整数二元运算且操作是 srem 时进入这个分支
            Integer d=constant(rem.group(3)); // 检查右操作数能否直接读成整数常量
            return d!=null && Math.abs((long)d)>1?(int)(Math.abs((long)d)-1):-1; // 已知非平凡除数时，余数的绝对值最多是除数绝对值减一
        } // 上面的情况会直接返回，其余情况继续往下判断
        Matcher select=CHOICE.matcher(rhs); // 尝试匹配整数 select
        if (!select.matches()) return -1; // 如果没有匹配到整数 select，就返回 -1
        int a=possibleMax(l,expr,select.group(2),visiting,depth+1); // 递归估计状态值的可能上界，限制搜索深度
        int b=possibleMax(l,expr,select.group(3),visiting,depth+1); // 递归估计状态值的可能上界，限制搜索深度
        return a>=0 && b>=0?Math.max(a,b):-1; // a 至少为 0 且 b 至少为 0 时取 Math.max(a,b)，否则取 -1
    } // possibleMax 处理完毕

    Map<String,Span> inductionRanges(Loop l,Set<String> guarded,Map<String,Span> proven) { // 把已证实的区间传入归纳分析
        return inductionRanges(l,guarded,proven,null); // 结合循环体下标范围和入口保护建立区间
    } // inductionRanges 处理完毕

    Map<String,Span> inductionRanges(Loop l,Set<String> guarded,Map<String,Span> proven,Span bodyIndex) { // 结合循环体下标范围和入口保护建立区间
        Map<String,Span> ranges=new LinkedHashMap<>(), defs=new LinkedHashMap<>(); // 分别记录各个值的范围、每个名字对应的定义
        Map<String,String> expr=new LinkedHashMap<>(); // 建表记录已知表达式
        for (String line:l.instructions()) { // 按原顺序检查循环体里的每条计算指令
            int eq=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            if (eq>=0) expr.put(line.substring(0,eq),line.substring(eq+3)); // 若这行定义了新值，就记下已知表达式
        } // 对 line 的处理结束，继续看下一项
        for (String key:l.initial().keySet()) { // 逐个检查循环头里需要从上一轮传过来的值
            if (key.equals(l.index())) continue; // 如果 key 与循环下标相同，就跳过这一项
            int max=possibleMax(l,expr,key,new HashSet<>(),0); // 递归估计状态值的可能上界，限制搜索深度
            if (max<0 && expr.getOrDefault(l.next().get(key),"").startsWith("select i1 ")) { // 暂时没推到上界时，试试从下一轮的 select 找线索
                int hint=0; // 把 hint 设为 0
                for (String rhs:expr.values()) { // 逐个取出 expr 里保存的内容
                    Matcher test=COMPARE.matcher(rhs); // 尝试提取比较方式和左右两个操作数
                    if (!test.matches() || !test.group(1).startsWith("s")) continue; // 如果没有匹配到整数比较或 test.group(1) 不以“s”开头，就跳过这一项
                    Integer limit=constant(test.group(3)); // 检查右操作数能否直接读成整数常量
                    if (limit!=null && limit>0 && limit<(1<<28)) hint=Math.max(hint,limit); // 上界是小于 2 的 28 次方的正数时，把它纳入估算
                } // 对 rhs 的处理结束，继续看下一项
                if (hint>0) max=4*Integer.highestOneBit(hint)-1; // 若 hint 大于 0，就根据前面的值计算最大值
            } // 这个分支到这里结束
            if (max<=0) continue; // 如果 max 不超过 0，就跳过这一项
            Integer seed=constant(l.initial().get(key)); // 检查 key 的初值能否直接读成整数常量
            if (seed!=null && seed<0) continue; // 如果 seed 已经有值且 seed 小于 0，就跳过这一项
            if (seed!=null) max=Math.max(max,seed); // 若 seed 已经有值，就取较大值，确定最大值
            if (seed==null && !l.initial().get(key).startsWith("%")) continue; // 初值既不是已知常量也不是局部名字时，跳过这个候选
            ranges.put(key,new Span(0,max)); // 记下 key 的取值范围，供后续判断使用
        } // 对 key 的处理结束，继续看下一项
        while (!ranges.isEmpty()) { // 只要各个值的范围不为空就继续下一步
            defs.clear(); // 清空每个名字对应的定义，避免沿用上次的记录
            defs.putAll(ranges); // 把 ranges 合并进 defs
            defs.putAll(proven); // 把 proven 合并进 defs
            Integer start=constant(l.start()), end=constant(l.limit()); // 分别尝试把这几个操作数解析成常量，不能确定时保留 null
            if (bodyIndex!=null) defs.put(l.index(),bodyIndex); // 若 bodyIndex 已经有值，就按结果名记住生成它的指令，方便稍后反查
            else if (start!=null && start>=0) defs.put(l.index(),new Span(0,end==null || end<=0?Integer.MAX_VALUE-1L:end-1L)); // 若 start 已经有值且 start 至少为 0，就按结果名记住生成它的指令，方便稍后反查
            expr.forEach((name,rhs)->defs.put(name,proven.getOrDefault(name, // 依次处理 expr 中的每个条目
                    rhs.startsWith("select i1 ")?selectedRange(defs,expr,rhs,4):Span.infer(defs,rhs)))); // 条件选择和普通算术分别用对应的方法推断范围
            boolean dropped=ranges.entrySet().removeIf(e->{ // 把本轮无法继续保证的范围去掉，记录有没有删过
                Span r=Span.get(defs,l.next().get(e.getKey())); // 查询 defs 的范围，常量本身就是上下界
                return r.lo()<0 || r.hi()>e.getValue().hi(); // 检查取值范围和符号限制
            }); // 这个条目的处理结束
            if (!dropped) break; // 如果标记 dropped 为假，就停止这次查找
        } // 重新检查循环条件，决定是否继续
        for (String key:ranges.keySet()) // 依次检查各个值的范围中登记的名字
            if (constant(l.initial().get(key))==null) guarded.add(key); // 若解析出的整数还没确定时，把 key 记入已经保护的项的集合
        return ranges; // 返回各个值的范围
    } // inductionRanges 处理完毕

    Map<String,Span> specializeRanges(Loop l,BasicBlock fast,BasicBlock batch,Map<String,String> fastNames, // 为满足区间条件的循环构造专门路径
                                  Map<String,Span> bounds,Span bodyIndex) { // 传入已知范围和本轮循环体可见的下标区间
        if (!terminator(l.before()).equals("br label %"+fast.name)) return Map.of(); // 检查块末跳转是否符合预期
        Set<String> guarded=new LinkedHashSet<>(); // 用集合记录已经保护的项
        Map<String,Span> ranges=inductionRanges(l,guarded,Map.of(),bodyIndex); // 结合循环体下标范围和入口保护建立区间
        Map<String,Span> inputs=new LinkedHashMap<>(); // 建表记录各个输入值
        if (ranges.isEmpty() && l.instructions().size()<=32 // 检查循环体长度和处理成本
                && l.instructions().stream().anyMatch(line->line.contains(" = srem "))) { // 看循环体内是否含有能利用下标范围的取余运算
            Set<String> local=new HashSet<>(l.initial().keySet()); // 拷贝当前内容，准备单独处理 local
            local.add(l.condition()); // 把 l 的循环条件加入 local
            for (String line:l.instructions()) { // 按原顺序检查循环体里的每条计算指令
                int eq=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
                if (eq<0) continue; // 没有等号就没有新的定义，继续看下一条
                local.add(line.substring(0,eq)); // 把当前结果加入 local
                Matcher op=BINARY.matcher(line.substring(eq+3)); // 按整数二元运算的格式匹配，提取运算符和左右两项
                if (op.matches()) for (String v:List.of(op.group(2),op.group(3))) // 匹配到整数二元运算，接着检查它的操作数
                    if (v.startsWith("%") && !local.contains(v)) inputs.put(v,new Span(0,65535)); // 若 v 是局部名字且 local 中没有 v，就记下各个输入值，按 v 查找
            } // 对 line 的处理结束，继续看下一项
            if (inputs.size()>2 || inputs.isEmpty()) return Map.of(); // 如果各个输入值的数量大于 2 或各个输入值为空，就返回空表
            ranges=inductionRanges(l,guarded,inputs,bodyIndex); // 结合循环体下标范围和入口保护建立区间
        } // 这个分支到这里结束
        if (ranges.isEmpty()) return Map.of(); // 如果各个值的范围为空，就返回空表
        boolean checked=!guarded.isEmpty() || !inputs.isEmpty(); // 判断已经保护的项不为空或各个输入值不为空
        if (checked) { // 这里处理标记 checked 为真的情况
            if (guarded.size()+inputs.size()>3 || l.instructions().size()>32) return Map.of(); // 检查循环体长度和处理成本
            List<String> check=l.before().lines; // 取出前置块中待处理的指令列表
            check.remove(check.size()-1); // 从 check 去掉 check.size()-1
            String valid=null; // 暂时还没有找到方案是否有效
            Map<String,String> copies=new LinkedHashMap<>(); // 建表记录已经生成的特化副本
            for (var e:inputs.entrySet()) { // 逐项取出 inputs 里的键和对应的值
                String copy=ir.emit(check,"and i32 "+e.getKey()+", "+e.getValue().hi()); // 按位与留下两边共同为 1 的位，结果记作 copy
                copies.put(e.getKey(),copy); // 记下已经生成的特化副本，按 e 的键查找
                bounds.put(copy,e.getValue()); // 记下 copy 的取值范围，供后续判断使用
                String small=ir.emit(check,"icmp eq i32 "+copy+", "+e.getKey()); // 检查两边是否相等
                valid=valid==null?small:ir.emit(check,"and i1 "+valid+", "+small); // 根据条件决定是否所有条件都成立才通过
            } // 对 e 的处理结束，继续看下一项
            if (!copies.isEmpty()) batch.lines.replaceAll(s->renameValues(s,copies)); // 若已经生成的特化副本不为空，就按新的替换关系逐项改写 batch.lines
            for (String key:guarded) { // 从已经保护的项中逐个取出 key
                String small=ir.emit(check,"icmp ule i32 "+l.initial().get(key)+", "+ranges.get(key).hi()); // 按无符号数判断左边是否小于等于右边
                valid=valid==null?small:ir.emit(check,"and i1 "+valid+", "+small); // 根据条件决定是否所有条件都成立才通过
            } // 对 key 的处理结束，继续看下一项
            check.add("br i1 "+valid+", label %"+fast.name+", label %"+l.head().name); // 条件为真就去 fast，否则去循环头
            for (int i=0;i<l.head().lines.size();i++) { // 用 i 逐项遍历循环头的指令
                String line=l.head().lines.get(i); // 取出循环头的指令中下标为 i 的那一行
                if (!line.contains(" = phi i32 ")) break; // 如果 line 中没有 “= phi i32”，就停止这次查找
                String key=line.substring(0,line.indexOf(" = ")); // 取等号左侧定义的结果名
                l.head().lines.set(i,line+", [ "+l.initial().get(key)+", %"+l.before().name+" ]"); // 把改写后的内容放回循环头的指令的对应位置
            } // 本轮处理完，更新 i 再检查循环条件
        } // 对 checked 成立时的处理到这里结束
        for (var entry:ranges.entrySet()) { // 逐项取出 ranges 里的键和对应的值
            bounds.put(fastNames.get(entry.getKey()),entry.getValue()); // 记下该结果的取值范围，供后续判断使用
            if (!checked) bounds.put(entry.getKey(),entry.getValue()); // 若标记 checked 为假，就记下 entry 的键的取值范围，供后续判断使用
        } // 对 entry 的处理结束，继续看下一项
        if (guarded.isEmpty() || !inputs.isEmpty()) return Map.of(); // 如果已经保护的项为空或各个输入值不为空，就返回空表
        return ranges; // 返回各个值的范围
    } // specializeRanges 处理完毕

    void retryRanges(Map<String,BasicBlock> blocks,Loop l,BasicBlock fast,Map<String,String> wide, // 先执行一段前缀，再检查能否转入批量路径
                             Map<String,Span> ranges,int width) { // ranges 是待验证的范围，width 是快路径每批的步数
        if (ranges.isEmpty() || !l.start().equals("0") || l.instructions().size()>22 // 检查循环体长度和处理成本
                || l.limit().equals("undef") || l.initial().containsValue("undef")) return; // 提前结束当前方法
        String edge=terminator(l.before()); // 取出块末指令，看下一步跳到哪里或返回什么
        String fallback=", label %"+l.head().name; // 把各部分拼成回退路径
        if (!edge.endsWith(", label %"+fast.name+fallback)) return; // 原跳转必须能区分快路径和回退路径，否则不改图
        int n=l.initial().size(); // 统计循环初值的数量
        if (fast.lines.size()<=n || fast.lines.get(n).contains(" = phi ")) return; // 前面预期的 phi 数量不对，就不能按原位置插入新的计算
        int i=0; // 把 i 设为 0
        for (String key:l.initial().keySet()) { // 逐个检查循环头里需要从上一轮传过来的值
            String group=fast.lines.get(i),scalar=l.head().lines.get(i++); // 取出同一状态在批量循环头和原标量循环头的两条指令
            if (!group.startsWith(wide.get(key)+" = phi i32 ") || !scalar.startsWith(key+" = phi i32 ") // 检查合流时各个输入的来源
                    || !l.initial().get(key).equals(edgeValue(group,l.before().name)) // 确认快路径和原循环使用相同的初值
                    || !l.initial().get(key).equals(edgeValue(scalar,l.before().name))) return; // 提前结束当前方法
        } // 对 key 的处理结束，继续看下一项
        for (String line:l.instructions()) { // 按原顺序检查循环体里的每条计算指令
            int at=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            if (at<=0 || line.contains("undef") || line.contains("poison")) return; // 如果 at 不超过 0 或 line 中有 “undef”或 line 中有 “poison”，就提前返回
            String rhs=line.substring(at+3); // 跳过等号和空格，只保留右侧的计算内容
            if (!BINARY.matcher(rhs).matches() && !CHOICE.matcher(rhs).matches() // 检查整数二元运算、整数 select、整数比较的格式和操作数
                    && !COMPARE.matcher(rhs).matches() && !rhs.startsWith("zext ")) return; // 提前结束当前方法
        } // 对 line 的处理结束，继续看下一项
        int prefix=width*1; // 用 width 乘以 1，算出前缀状态
        Integer trips=constant(l.limit()); // 检查循环的终止边界是不是已知整数
        if (trips!=null && trips<prefix+width) return; // 如果 trips 已经有值且 trips 小于 prefix+width，就提前返回
        int chains=0; // 把 chains 设为 0
        for (String line:l.instructions()) if (line.contains(" = srem i32 ")) chains++; // 按原顺序检查循环体里的每条计算指令
        if (chains<2) return; // 如果 chains 小于 2，就提前返回
        BasicBlock pre=new BasicBlock("p6again"+ir.nextOptimized++); // 新建进入循环前做准备的基本块
        BasicBlock step=new BasicBlock("p6warmup"+ir.nextOptimized++); // 新建保存 step 路径指令的基本块
        BasicBlock check=new BasicBlock("p6recheck"+ir.nextOptimized++); // 新建检查条件的基本块
        List<String> code=l.before().lines; // 取出前置块中待处理的指令列表
        code.set(code.size()-1,edge.substring(0,edge.length()-fallback.length())+", label %"+pre.name); // 把改写后的内容放回将要生成的指令的对应位置
        String enough=ir.emit(pre.lines,"icmp sge i32 "+l.limit()+", "+(prefix+width)); // 判断左边是否大于等于右边
        pre.lines.add("br i1 "+enough+", label %"+step.name+", label %"+l.head().name); // 条件为真就去 step，否则去循环头
        Map<String,String> names=new LinkedHashMap<>(); // 建表记录原名和新值的对应关系
        names.put(l.condition(),"true"); // 登记替换关系，后面用真代替 l 的循环条件
        for (String key:l.initial().keySet()) names.put(key,ir.fresh()); // 逐个检查循环头里需要从上一轮传过来的值，为这份副本中的结果分配新名字，避免和原定义冲突
        for (String line:l.instructions()) names.put(line.substring(0,line.indexOf(" = ")),ir.fresh()); // 按原顺序检查循环体里的每条计算指令，为这份副本中的结果分配新名字，避免和原定义冲突
        String valid=null; // 暂时还没有找到方案是否有效
        i=0; // 把 i 设为 0
        for (String key:l.initial().keySet()) { // 逐个检查循环头里需要从上一轮传过来的值
            String current=renameValues(l.next().get(key),names); // 按新旧名字对照表改写当前用到的名字
            step.lines.add(names.get(key)+" = phi i32 [ "+l.initial().get(key)+", %"+pre.name+" ], [ "+current+", %"+step.name+" ]"); // 为每条来边列出对应的值，运行时只取其中一个
            String incoming=", [ "+current+", %"+check.name+" ]"; // 把各部分拼成 incoming 所需的文本
            fast.lines.set(i,fast.lines.get(i)+incoming); // 把改写后的内容放回批量路径的指令的对应位置
            l.head().lines.set(i,l.head().lines.get(i).replace(", %"+l.before().name+" ]",", %"+pre.name+" ]")+incoming); // 更新这条指令中已改变的名字或跳转目标
            i++; // 把 i 加一
            if (ranges.containsKey(key)) { // 这里处理 ranges 中有 key 的情况
                String ok=ir.emit(check.lines,"icmp ule i32 "+current+", "+ranges.get(key).hi()); // 按无符号数判断左边是否小于等于右边
                valid=valid==null?ok:ir.emit(check.lines,"and i1 "+valid+", "+ok); // 根据条件决定是否所有条件都成立才通过
            } // 这个分支到这里结束
        } // 对 key 的处理结束，继续看下一项
        for (String line:l.instructions()) step.lines.add(renameValues(line,names)); // 按原顺序检查循环体里的每条计算指令，复制这条指令，同时换成当前路径的新名字
        String j=renameValues(l.next().get(l.index()),names); // 按新旧名字对照表改写当前用到的名字
        String again=ir.emit(step.lines,"icmp ult i32 "+j+", "+prefix); // 按无符号数判断 j 是否小于 prefix
        step.lines.add("br i1 "+again+", label %"+step.name+", label %"+check.name); // 条件为真就去 step，否则去 check
        check.lines.add("br i1 "+valid+", label %"+fast.name+", label %"+l.head().name); // 条件为真就去 fast，否则去循环头
        for (BasicBlock b:List.of(pre,step,check)) blocks.put(b.name,b); // 逐个处理这几个新块，按名字登记到块表，把 b 按标签加入块表
    } // retryRanges 处理完毕

} // RangeAnalysis 的定义到这里结束

final class MatrixLayout { // 识别矩阵形状，估计不同访问顺序的代价
    private static final Pattern GLOBAL=Pattern.compile("(@global\\.\\w+) = global \\[(\\d+) x \\[(\\d+) x i32\\]\\] zeroinitializer"); // 定义正则，后面用来识别全局对象
    private static final Pattern LOCAL=Pattern.compile("(%\\w+) = alloca \\[(\\d+) x \\[(\\d+) x i32\\]\\]"); // 定义正则，后面用来识别局部分配
    private static final Pattern ROW=Pattern.compile("(%\\w+) = getelementptr \\[(\\d+) x \\[(\\d+) x i32\\]\\], ptr (\\S+), i32 0, i32 (\\S+)"); // 定义正则，后面用来识别矩阵行地址
    private static final Pattern ITEM=Pattern.compile("(%\\w+) = getelementptr \\[(\\d+) x i32\\], ptr (\\S+), i32 0, i32 (\\S+)"); // 定义正则，后面用来识别下标访问
    private static final Pattern REF=Pattern.compile("@global\\.\\w+|%\\w+"); // 定义正则，后面用来识别地址引用
    private record Shape(String rows,String columns) {} // 保存矩阵的总行数与列数
    private record Row(String base,String index) {} // 记录行指针所属的矩阵和行下标
    private final Optimizer ir; // 保存共享的优化器，生成临时名和调用其他优化时用它
    private final Map<String,Shape> globals=new LinkedHashMap<>(); // 建表记录全局对象信息
    private final Map<String,String> declaredIn=new LinkedHashMap<>(); // 建表记录定义所在的位置
    private String current; // 保存当前函数名，避免同名参数跨函数串用

    MatrixLayout(Optimizer ir,String[] lines) { // 从模块扫描全局矩阵与函数相关信息
        this.ir=ir; // 把传入的优化器保存下来，各方法共用它的编号
        Map<String,Integer> owners=new HashMap<>(); // 建表记录所属关系
        int owner=0; // 把 owner 设为 0
        String header=""; // 从空串开始，后面逐步拼出 header
        for (String line:lines) { // 逐行扫描这段指令
            if (line.startsWith("define ")) {owner++;header=line;} // line 以“define”开头时，把每项所属的对象加一，把 header 改为 line
            Matcher declaration=GLOBAL.matcher(line); // 尝试匹配全局对象
            if (declaration.matches()) { // 匹配到全局对象，接着检查它的操作数
                globals.put(declaration.group(1),new Shape(declaration.group(2),declaration.group(3))); // 记下全局对象信息
            } else if (line.contains("@global.")) { // 这里处理 line 中有 “@global.”的情况
                Matcher ref=REF.matcher(line); // 尝试匹配地址引用
                while (ref.find()) if (ref.group().startsWith("@")) { // 在这条指令里继续查找地址引用
                    Integer previous=owners.putIfAbsent(ref.group(),owner); // 首次出现就登记，已存在则取出之前保存的结果
                    declaredIn.putIfAbsent(ref.group(),header); // 还没登记过才添加，已有记录不覆盖
                    if (previous!=null && previous!=owner) globals.remove(ref.group()); // 这里处理 previous 已经有值且 previous 不等于 owner 的情况
                } // 这个分支到这里结束
            } // 这个分支到这里结束
        } // 对 line 的处理结束，继续看下一项
    } // 构造完成，后面可以使用这个对象

    void enter(String header) { current=header; } // 切换到当前函数的矩阵分析上下文

    void ranges(Map<String,BasicBlock> blocks,Map<String,Span> known,Map<String,Span> indices) { // 从矩阵访问关系提取可用范围信息
        Map<String,Span> candidate=new LinkedHashMap<>(); // 建表记录待验证的候选项
        Span zero=new Span(0,0); // 用 0 和 0 确定范围两端
        for (String name:globals.keySet()) // 依次检查全局对象信息中登记的名字
            if (current.equals(declaredIn.get(name))) candidate.put(name,zero); // 若 current 与 declaredIn[name] 相同，就记下待验证的候选项，按 name 查找
        for (String line:blocks.get("entry").lines) { // 逐行检查这一段指令
            Matcher decl=LOCAL.matcher(line); // 尝试匹配局部分配
            if (decl.matches()) candidate.put(decl.group(1),zero); // 若匹配到局部分配，就记下待验证的候选项
        } // 对 line 的处理结束，继续看下一项
        if (candidate.isEmpty()) return; // 如果待验证的候选项为空，就提前返回
        Map<String,String> rows=new LinkedHashMap<>(),cells=new LinkedHashMap<>(),reads=new LinkedHashMap<>(); // 分别记录各行的地址信息、cells、读取信息
        Map<String,List<String>> writes=new LinkedHashMap<>(); // 建表记录写入信息
        for (BasicBlock b:blocks.values()) for (String s:b.lines) { // 逐块逐行检查函数里的指令
            Matcher m=ROW.matcher(s); // 尝试匹配矩阵行地址
            if (m.matches() && candidate.containsKey(m.group(4))) rows.put(m.group(1),m.group(4)); // 匹配到矩阵行地址且 candidate 中有 m 匹配出的第 4 项时进入这个分支
        } // 对 s 的处理结束，继续看下一项
        for (BasicBlock b:blocks.values()) for (String s:b.lines) { // 逐块逐行检查函数里的指令
            Matcher m=ITEM.matcher(s); // 尝试匹配下标访问
            if (m.matches() && rows.containsKey(m.group(3))) cells.put(m.group(1),rows.get(m.group(3))); // 匹配到下标访问且 rows 中有 m 匹配出的第 3 项时进入这个分支
        } // 对 s 的处理结束，继续看下一项
        if (cells.isEmpty()) return; // 如果 cells 为空，就提前返回
        for (BasicBlock b:blocks.values()) for (String s:b.lines) { // 逐块逐行检查函数里的指令
            int at=s.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            String key=at<0?"":s.substring(0,at); // 这行没有定义新值时取空串，否则取 s.substring(0,at)
            Matcher r=READ32.matcher(s),w=WRITE32.matcher(s); // 分别匹配整数读取和整数写入
            String access=null; // 先用 null 表示 access 还没确定
            if (r.matches() && cells.containsKey(r.group(2))) { // 匹配到整数读取且 cells 中有读取地址时进入这个分支
                access=r.group(2); // 从匹配结果中取出读取地址
                reads.put(key,cells.get(access)); // 记下读取信息，按 key 查找
            } else if (w.matches() && cells.containsKey(w.group(2))) { // 匹配到整数写入且 cells 中有目标地址时进入这个分支
                access=w.group(2); // 从匹配结果中取出目标地址
                writes.computeIfAbsent(cells.get(access),v->new ArrayList<>()).add(w.group(1)); // 把写入值加入对应列表
            } // 这个分支到这里结束
            Matcher use=REGISTER.matcher(at<0?s:s.substring(at+3)); // 准备找出这段文字里所有以 % 开头的名字
            while (use.find()) { // 在这条指令里继续查找寄存器名
                String name=use.group(); // 从匹配结果中取出当前寄存器名
                if (rows.containsKey(name) && !cells.containsKey(key)) candidate.remove(rows.get(name)); // 这里处理 rows 中有 name 且 cells 中没有 key 的情况
                if (cells.containsKey(name) && !name.equals(access)) candidate.remove(cells.get(name)); // 这里处理 cells 中有 name 且 name 与 access 不同的情况
            } // 重新检查循环条件，决定是否继续
            use=REF.matcher(at<0?s:s.substring(at+3)); // 尝试匹配地址引用
            while (use.find()) if (!use.group().equals(rows.get(key))) candidate.remove(use.group()); // 在这条指令里继续查找寄存器名
        } // 对 s 的处理结束，继续看下一项
        candidate.keySet().retainAll(writes.keySet()); // 取交集，只留下两边都包含的项
        if (candidate.isEmpty()) return; // 如果待验证的候选项为空，就提前返回
        for (int round=0;round<8;round++) { // 从 0 开始，用 round 依次处理 8 项
            Map<String,Span> facts=new LinkedHashMap<>(known); // 复制已经确定的范围，后面的修改只影响这份副本
            facts.putAll(indices); // 把 indices 合并进 facts
            for (var e:reads.entrySet()) // 逐项取出 reads 里的键和对应的值
                if (candidate.containsKey(e.getValue())) facts.put(e.getKey(),candidate.get(e.getValue())); // 若 candidate 中有 e 的值，就记下 e 的键的取值范围，供后续判断使用
            for (BasicBlock b:blocks.values()) for (String s:b.lines) { // 逐块逐行检查函数里的指令
                int at=s.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
                if (at<0) continue; // 没有等号就没有新的定义，继续看下一条
                String key=s.substring(0,at); // 取等号左侧定义的结果名
                if (!facts.containsKey(key)) facts.put(key,Span.infer(facts,s.substring(at+3))); // 若 facts 中没有 key，就记下 key 的取值范围，供后续判断使用
            } // 对 s 的处理结束，继续看下一项
            boolean changed=false; // 开始新一轮，先清掉上次的改动标记
            for (var e:candidate.entrySet()) { // 逐项取出 candidate 里的键和对应的值
                Span range=e.getValue(); // 取出当前表项中保存的取值范围
                for (String value:writes.get(e.getKey())) range=range.union(Span.get(facts,value)); // 同一个数组可能写入不同的数，范围要覆盖所有写入，不能只看最后一次
                if (!range.equals(e.getValue())) { // 这里处理 range 与 e 的值不同的情况
                    e.setValue(round>=5?Span.FULL:range); // 反复更新后范围还在扩大，就退回完整范围，避免拿不可靠的界去删判断
                    changed=true; // 候选范围发生变化，下一轮还得继续检查所有依赖项
                } // 这个分支到这里结束
            } // 对 e 的处理结束，继续看下一项
            if (changed) continue; // 如果这一轮有改动，就跳过这一项
            for (var r:reads.entrySet()) { // 逐项取出 reads 里的键和对应的值
                Span s=candidate.get(r.getValue()); // 查找待验证的候选项，用 r 的值定位
                if (s!=null && !s.equals(Span.FULL)) known.put(r.getKey(),s); // 若 s 已经有值且 s 与 Span.FULL 不同，就记下 r 的键的取值范围，供后续判断使用
            } // 对 r 的处理结束，继续看下一项
            return; // 提前结束当前方法
        } // 本轮处理完，更新 round 再检查循环条件
    } // ranges 处理完毕

    void apply(Map<String,BasicBlock> blocks,Map<String,Set<String>> loops) { // 对可统一重写的矩阵交换行列寻址顺序
        if (loops.isEmpty()) return; // 如果循环及包含的块为空，就提前返回
        Map<String,Shape> eligible=new LinkedHashMap<>(globals); // 复制全局对象信息，后面的修改只影响这份副本
        for (String line:blocks.get("entry").lines) { // 逐行检查这一段指令
            Matcher decl=LOCAL.matcher(line); // 尝试匹配局部分配
            if (decl.matches()) eligible.put(decl.group(1),new Shape(decl.group(2),decl.group(3))); // 若匹配到局部分配，就记下仍满足条件的候选项
        } // 对 line 的处理结束，继续看下一项
        if (eligible.isEmpty()) return; // 如果仍满足条件的候选项为空，就提前返回
        Map<String,Row> rows=new LinkedHashMap<>(); // 建表记录各行的地址信息
        for (BasicBlock b:blocks.values()) for (String line:b.lines) { // 逐块逐行检查函数里的指令
            Matcher row=ROW.matcher(line); // 尝试匹配矩阵行地址
            if (row.matches() && eligible.containsKey(row.group(4))) { // 匹配到矩阵行地址且 eligible 中有 row 匹配出的第 4 项时进入这个分支
                Shape shape=eligible.get(row.group(4)); // 查找仍满足条件的候选项
                if (!shape.rows.equals(row.group(2)) || !shape.columns.equals(row.group(3))) { // 检查匹配到的操作数是否符合要求
                    eligible.remove(row.group(4)); // 从 eligible 去掉 row 匹配出的第 4 项
                    continue; // 跳过本轮剩下的代码，继续下一轮
                } // 这个分支到这里结束
                rows.put(row.group(1),new Row(row.group(4),row.group(5))); // 记下各行的地址信息，按 row 匹配出的第 1 项查找
            } // 这个分支到这里结束
        } // 对 line 的处理结束，继续看下一项
        if (rows.isEmpty()) return; // 如果各行的地址信息为空，就提前返回

        Map<String,Long> score=new HashMap<>(); // 建表记录候选方案的评分
        for (BasicBlock b:blocks.values()) { // 结合每个块所在的循环，估算不同矩阵访问顺序的成本
            BasicBlock inner=null; // 暂时还没有找到内层循环
            int depth=0, size=Integer.MAX_VALUE; // 从零层开始统计嵌套深度，并准备记录最小规模
            for (var loop:loops.entrySet()) if (loop.getValue().contains(b.name)) { // 逐项取出 loops 里的键和对应的值
                depth++; // 把嵌套深度加一
                if (loop.getValue().size()<size) { // 这里处理 loop.getValue() 的数量小于 size 的情况
                    size=loop.getValue().size(); // 统计 loop.getValue() 的数量
                    inner=blocks.get(loop.getKey()); // 按跳转目标找内层循环
                } // 这个分支到这里结束
            } // 这个分支到这里结束
            Set<String> carried=new HashSet<>(); // 用集合记录跨轮传递的值
            if (inner!=null) for (String line:inner.lines) { // 这里处理 inner 已经有值的情况
                int at=line.indexOf(" = phi i32 "); // 查找“= phi i32”首次出现的位置
                if (at>0) carried.add(line.substring(0,at)); // 若 at 大于 0，就收集跨轮传递的值，留给后面统一处理
            } // 对 line 的处理结束，继续看下一项
            for (String line:b.lines) { // 逐行检查 b 的指令
                int eq=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
                Matcher first=ROW.matcher(line), last=ITEM.matcher(line); // 分别匹配矩阵行地址和下标访问
                String allowed=null; // 先用 null 表示 allowed 还没确定
                if (first.matches() && rows.containsKey(first.group(1))) allowed=first.group(4); // 若匹配到矩阵行地址且 rows 中有 first 匹配出的第 1 项，就取第 4 组内容存入 allowed
                if (last.matches() && rows.containsKey(last.group(3))) { // 匹配到下标访问且 rows 中有 last 匹配出的第 3 项时进入这个分支
                    Row row=rows.get(last.group(3)); // 查找各行的地址信息
                    Shape shape=eligible.get(row.base); // 查找仍满足条件的候选项，用 row.base 定位
                    if (shape==null) continue; // shape 还没确定时，跳过这一项
                    if (!last.group(2).equals(shape.columns)) { eligible.remove(row.base); continue; } // last 匹配出的第 2 项与 shape.columns 不同时，从 eligible 去掉 row.base，跳到下一轮
                    allowed=last.group(3); // 取第 3 组内容存入 allowed
                    boolean i=carried.contains(row.index), j=carried.contains(last.group(4)); // 分别看行和列的下标是不是随循环变化的量
                    if (i!=j) score.merge(row.base,(i?1L:-1L)<<Math.min(20,2*depth),Long::sum); // 若 i 不等于 j，就更新 score 中的记录，同一个键的结果需要合并
                } // 这个分支到这里结束
                Matcher uses=REF.matcher(eq<0?line:line.substring(eq+3)); // 尝试匹配地址引用
                while (uses.find()) { // 在这条指令里继续查找地址引用
                    String operand=uses.group(); // 从匹配结果中取出 uses 匹配的内容
                    if (operand.equals(allowed)) continue; // 如果 operand 与 allowed 相同，就跳过这一项
                    eligible.remove(operand); // 从 eligible 去掉 operand
                    if (rows.containsKey(operand)) eligible.remove(rows.get(operand).base); // 若 rows 中有 operand，就从 eligible 去掉对应项
                } // 重新检查循环条件，决定是否继续
            } // 对 line 的处理结束，继续看下一项
        } // 对 b 的处理结束，继续看下一项
        eligible.keySet().removeIf(base->score.getOrDefault(base,0L)<=0); // 按条件从 eligible.keySet() 中删去不再需要的项
        if (eligible.isEmpty()) return; // 如果仍满足条件的候选项为空，就提前返回
        for (BasicBlock b:blocks.values()) { // 确认候选以后，统一修改所有涉及该矩阵的地址计算
            List<String> replacement=new ArrayList<>(); // 准备存放替换后的内容
            for (String line:b.lines) { // 逐行检查 b 的指令
                Matcher first=ROW.matcher(line), last=ITEM.matcher(line); // 分别匹配矩阵行地址和下标访问
                if (first.matches() && eligible.containsKey(first.group(4))) continue; // 检查矩阵行地址的格式和操作数，满足条件时跳到下一轮
                if (last.matches()) { // 匹配到下标访问，接着检查它的操作数
                    Row row=rows.get(last.group(3)); // 查找各行的地址信息
                    if (row!=null && eligible.containsKey(row.base)) { // 这里处理 row 已经有值且 eligible 中有 row.base 的情况
                        Shape shape=eligible.get(row.base); // 查找仍满足条件的候选项，用 row.base 定位
                        String columns="["+shape.rows+" x i32]"; // 把各部分拼成 columns 所需的文本
                        String p=ir.emit(replacement,"getelementptr ["+shape.columns+" x "+columns+"], ptr " // 按元素类型和下标算地址，暂时不读写内存
                                +row.base+", i32 0, i32 "+last.group(4)); // 先换成原来的列下标，下一次寻址再选原来的行
                        line=last.group(1)+" = getelementptr "+columns+", ptr "+p+", i32 0, i32 "+row.index; // 拼好寻址指令，后面再补上具体下标
                    } // 这个分支到这里结束
                } // 这一类指令的匹配处理完成
                replacement.add(line); // 把当前项加入替换后的内容
            } // 对 line 的处理结束，继续看下一项
            b.lines=replacement; // 把整理后的指令写回 b 块
        } // 对 b 的处理结束，继续看下一项
    } // apply 处理完毕
} // MatrixLayout 的定义到这里结束

final class CompactStorage { // 为有范围证明的数组选择更窄的存储类型
    private static final Pattern USE=Pattern.compile("%[\\w.$]+|@global\\.\\w+"); // 定义正则，后面用来识别变量引用
    private static final Pattern GEP=Pattern.compile("getelementptr (\\[\\d+ x i32\\]|i32), ptr (\\S+), (.+)"); // 定义正则，后面用来识别取地址指令
    private static final Pattern LOAD=Pattern.compile("load (i32|<\\d+ x i32>), ptr (\\S+?)(?:, align \\d+)?"); // 定义正则，后面用来识别读取指令
    private static final Pattern STORE=Pattern.compile("store (i32|<\\d+ x i32>) (.+), ptr (\\S+?)(?:, align \\d+)?"); // 定义正则，后面用来识别写入指令
    private static final class Layout { // 追踪数组原类型、新类型、扩展规则和有效性
        final String root,source,type,extend; // 记录原对象、原类型、缩窄后的类型和读回时的扩展方式
        boolean valid=true,declared=false; // 先假设可以压缩，后面必须找到并核实实际声明
        Layout(String root,String source,String type,boolean signed) { // 选定符号扩展或零扩展
            this.root=root;this.source=source;this.type=type;this.extend=signed?"sext":"zext"; // 把传入的原始对象保存在当前对象中
        } // 构造完成，后面可以使用这个对象
        String cast(String old) { return old.replace("i32",type); } // 为特定布局替换元素类型文本
    } // Layout 的定义到这里结束

    private record Change(int line,Layout layout,String text) {} // 保存要改写的行号、布局和目标指令
    private final Map<String,Layout> candidates=new LinkedHashMap<>(); // 建表记录可供后面选择的候选项
    private final List<Change> changes=new ArrayList<>(); // 准备存放需要修改的位置
    private final Map<String,Layout> scanLayouts=new LinkedHashMap<>(); // 建表记录扫描对象的存储布局

    void consider(String base,String source,long lo,long hi) { // 按数组大小和元素范围筛选候选布局
        if (!base.startsWith("@global.") && !base.matches("%v\\d+")) return; // 如果 base 不以“@global.”开头且 base 不符合给定格式，就提前返回
        Integer n=IR.constant(source.substring(1,source.indexOf(' '))); // 检查这个操作数能否直接读成整数常量
        if (n==null) return; // n 还没确定时，提前返回
        if (n>=256 && n<65536 && lo>=-32768 && hi<=(lo<0?32767:65535)) // 按数组长度和数值上下界判断是否值得压缩
            scanLayouts.put(base,new Layout(base,source,"i16",lo<0)); // 记下扫描对象的存储布局，按 base 查找
        if (n<16384) return; // 如果 n 小于 16384，就提前返回
        boolean signed=lo<0; // 判断 lo 小于 0
        String type; // 准备选择能完整容纳数组元素的整数类型
        if (lo>=-128 && hi<=(signed?127:255)) type="i8"; // 所有值都装得下一个字节时优先用 i8
        else if (n>=65536 && lo>=-32768 && hi<=(signed?32767:65535)) type="i16"; // 大数组还可以考虑 i16，负数和非负数允许的上界不同
        else return; // 提前结束当前方法
        candidates.put(base,new Layout(base,source,type,signed)); // 记下可供后面选择的候选项，按 base 查找
    } // consider 处理完毕

    record Element(String type,boolean signed) {} // 表示元素的窄类型和有无符号

    Element scan(String base,IR.Span threshold,boolean preferHalfwords) { // 为扫描循环选择允许的窄元素表示
        if (preferHalfwords && !candidates.containsKey(base)) { // 这里处理标记 preferHalfwords 为真且 candidates 中没有 base 的情况
            Layout d=scanLayouts.get(base); // 查找扫描对象的存储布局，用 base 定位
            if (d!=null) { // 这里处理 d 已经有值的情况
                int lower=d.extend.equals("sext")?-32768:0; // 操作是 sext 时取 -32768，否则取 0
                if (threshold.lo()>=lower && threshold.hi()<=lower+65535) // 检查取值范围和符号限制
                    candidates.put(base,d); // 记下可供后面选择的候选项，按 base 查找
            } // 这个分支到这里结束
        } // 这个分支到这里结束
        return comparison(base,threshold); // 检查比较阈值能否在窄类型中表示
    } // scan 处理完毕

    Element comparison(String base,IR.Span threshold) { // 检查比较阈值能否在窄类型中表示
        Layout d=candidates.get(base); // 查找可供后面选择的候选项，用 base 定位
        if (d==null) return null; // d 还没确定时，返回 null
        boolean signed=d.extend.equals("sext"); // 记录是否用符号扩展，后面读回时要按同样的方式还原
        int half=d.type.equals("i8")?128:32768; // d.type 与 “i8” 相同时取 128，否则取 32768
        if (threshold.lo()<(signed?-half:0) || threshold.hi()>=(signed?half:2*half)) return null; // 检查取值范围和符号限制，有一项不合要求就返回 null
        return new Element(d.type,signed); // 把各项信息合成 Element 返回
    } // comparison 处理完毕

    private void inspect(String[] lines,int from,int end) { // 逐段检查声明、地址、加载与写入是否兼容
        Map<String,Layout> pointers=new HashMap<>(candidates); // 复制可供后面选择的候选项，后面的修改只影响这份副本
        boolean progress; // 记录这一轮分析有没有发现新的信息
        do { // 先执行一遍，后面根据本轮有没有变化决定是否重来
            progress=false; // 把 progress 标为假
            for (int i=from;i<end;i++) { // 循环变量 i 从 from 开始，i 小于 end 时继续
                if (!lines[i].contains(" = getelementptr ")) continue; // 如果 lines[i] 中没有 “= getelementptr”，就跳过这一项
                String line=lines[i].trim(); // 去掉行首行尾的空白，便于匹配指令格式
                int at=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
                String dst=line.substring(0,at); // 取等号左侧定义的结果名
                if (pointers.containsKey(dst)) continue; // 如果 pointers 中有 dst，就跳过这一项
                Matcher p=GEP.matcher(line.substring(at+3)); // 尝试匹配取地址指令
                if (!p.matches()) continue; // 如果没有匹配到取地址指令，就跳过这一项
                Layout layout=pointers.get(p.group(2)); // 查找可复用的指针
                if (layout!=null) { // 这里处理 layout 已经有值的情况
                    pointers.put(dst,layout); // 记下可复用的指针，按 dst 查找
                    progress=true; // 把 progress 标为真
                } // 这个分支到这里结束
            } // 本轮处理完，更新 i 再检查循环条件
        } while (progress); // 本轮有改动就再从头检查，直到没有变化
        Map<String,Integer> mentions=new HashMap<>(); // 建表记录名字出现的位置
        for (int i=from;i<end;i++) { // 循环变量 i 从 from 开始，i 小于 end 时继续
            Matcher token=USE.matcher(lines[i]); // 尝试匹配变量引用
            while (token.find()) mentions.merge(token.group(),1,Integer::sum); // 在这条指令里继续查找变量引用
        } // 本轮处理完，更新 i 再检查循环条件
        for (int i=from;i<end;i++) { // 循环变量 i 从 from 开始，i 小于 end 时继续
            String line=lines[i].trim(); // 去掉行首行尾的空白，便于匹配指令格式
            int at=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            String rhs=at<0?line:line.substring(at+3); // 按“这行没有定义新值”的判断结果选择等号右侧的表达式的取值
            if (at>0) { // 这里处理 at 大于 0 的情况
                Layout d=candidates.get(line.substring(0,at)); // 查找可供后面选择的候选项
                if (d!=null) { // 这里处理 d 已经有值的情况
                    if (d.declared || !(rhs.equals("alloca "+d.source) || // 检查是否涉及额外的内存分配
                            rhs.equals("global "+d.source+" zeroinitializer"))) d.valid=false; // 发现不符合条件的情况，标记方案无效
                    d.declared=true; // 把 declared 标为真
                    changes.add(new Change(i,d,lines[i].replace(d.source,d.cast(d.source)))); // 更新这条指令中已改变的名字或跳转目标
                } // 这个分支到这里结束
            } // 这个分支到这里结束
            Matcher use=USE.matcher(rhs); // 尝试匹配变量引用
            while (use.find()) { // 在这条指令里继续查找变量引用
                String ptr=use.group(); // 从匹配结果中取出用到的名字
                Layout d=pointers.get(ptr); // 查找可复用的指针，用 ptr 定位
                if (d==null || !d.valid) continue; // 检查所需信息是否齐全，有一项不合要求就跳到下一轮
                Matcher p=GEP.matcher(rhs),r=LOAD.matcher(rhs),w=STORE.matcher(rhs); // 分别匹配取地址指令和读取指令和写入指令
                String fresh="%p6.pack."+i; // 把各部分拼成 fresh 所需的文本
                if (p.matches() && p.group(2).equals(ptr) // 检查取地址指令的格式和操作数
                        && (d.root.equals(ptr)?p.group(1).equals(d.source):p.group(1).equals("i32"))) { // 核实原对象及其衍生指针使用的类型是一致的
                    String key="getelementptr "+p.group(1)+","; // 拼好寻址指令，后面再补上具体下标
                    changes.add(new Change(i,d,lines[i].replace(key,d.cast(key)))); // 更新这条指令中已改变的名字或跳转目标
                } else if (!d.root.equals(ptr) && r.matches() && ptr.equals(r.group(2))) { // 这里处理 d.root 与 ptr 不同且匹配到读取指令且 ptr 与源地址相同的情况
                    String type=d.cast(r.group(1)); // 为特定布局替换元素类型文本
                    if (r.group(1).startsWith("<") && !r.group(1).equals("<4 x i32>")) { // 这里处理 r.group(1) 以“<”开头且结果名与 “<4 x i32>” 不同的情况
                        String dst=line.substring(0,at); // 取等号左侧定义的结果名
                        String suffix=" = trunc "+r.group(1)+" "+dst+" to "+type; // 把结果名和右侧计算拼成一条新的 IR 指令
                        if (i+1<end && lines[i+1].endsWith(suffix) && mentions.getOrDefault(dst,0)==2) { // 检查下一行能否与当前读取一起改写，避免漏掉别的用途
                            String small=lines[i+1].substring(0,lines[i+1].length()-suffix.length()); // 从 lines[i+1] 截出后面要分析的部分
                            changes.add(new Change(i,d,small+" = load "+type+", ptr "+ptr+", align 1")); // 从 ptr 指向的位置读出保存的值
                            changes.add(new Change(i+1,d,"")); // 收集需要修改的位置，留给后面统一处理
                        } else d.valid=false; // 发现不符合条件的情况，标记方案无效
                        continue; // 跳过本轮剩下的代码，继续下一轮
                    } // 这个分支到这里结束
                    changes.add(new Change(i,d,"  "+fresh+" = load "+type+", ptr "+ptr+", align 1\n  " // 保留结果名，按新的右侧表达式重写这条指令
                            +line.substring(0,at+3)+d.extend+" "+type+" "+fresh+" to "+r.group(1))); // 读出窄整数后，按符号扩展或零扩展恢复原来的计算类型
                } else if (!d.root.equals(ptr) && w.matches() && ptr.equals(w.group(3))) { // 这里处理 d.root 与 ptr 不同且匹配到写入指令且 ptr 与 w 匹配出的第 3 项相同的情况
                    String type=d.cast(w.group(1)); // 为特定布局替换元素类型文本
                    changes.add(new Change(i,d,"  "+fresh+" = trunc "+w.group(1)+" "+w.group(2)+" to "+type // 把这次更新的结果写回目标地址
                            +"\n  store "+type+" "+fresh+", ptr "+ptr+", align 1")); // 写回前先把值缩窄，再用新元素类型存到原位置
                } else d.valid=false; // 发现不符合条件的情况，标记方案无效
            } // 重新检查循环条件，决定是否继续
        } // 本轮处理完，更新 i 再检查循环条件
    } // inspect 处理完毕

    String apply(String module) { // 对通过整体检查的候选应用已记录的改动
        if (candidates.isEmpty()) return module; // 如果可供后面选择的候选项为空，就返回 module
        String[] lines=module.split("\n",-1); // 按换行拆出每条指令
        int start=0; // 把起点设为 0
        for (int i=0;i<lines.length;i++) if (lines[i].equals("}")) { // 用下标 i 遍历 lines 的各项
            inspect(lines,start,i+1); // 逐段检查声明、地址、加载与写入是否兼容
            start=i+1; // 用 i 加上 1，算出起点
        } // 这个分支到这里结束
        if (start<lines.length) inspect(lines,start,lines.length); // 若 start 小于 lines.length，就逐段检查声明、地址、加载与写入是否兼容
        for (Change c:changes) if (c.layout.valid && c.layout.declared) lines[c.line]=c.text; // 从需要修改的位置中逐个取出 c
        return String.join("\n",lines); // 按指定分隔符拼成完整的文本返回
    } // apply 处理完毕
} // CompactStorage 的定义到这里结束
