package impl; // 和其他优化类放在同一个包，方便共享类和方法

import java.util.*; // 引入存指令、查名字和去重用的集合
import java.util.regex.*; // 用正则从 IR 文本中提取操作数和标签
import static impl.IR.*; // 直接使用 IR 里的类型、指令匹配规则和图操作


final class LoopOptimizer { // 先判断能否少算几轮，再试向量化或展开，不够一批的部分留给原循环
    private final Optimizer ir; // 保存共享的优化器，生成临时名和调用其他优化时用它
    LoopOptimizer(Optimizer ir) { this.ir = ir; } // 保存模块上下文

    private boolean closeLinearLoop(Map<String,BasicBlock> blocks, Loop l) { // 尝试直接计算简单线性循环的最终状态
        Map<String,String> expressions = new LinkedHashMap<>(); // 建表记录已算过的表达式及其结果
        for (String line : l.instructions()) { // 按原顺序检查循环体里的每条计算指令
            int at = line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            if (at < 0 || !BINARY.matcher(line.substring(at+3)).matches() // 检查整数二元运算的格式和操作数
                    || line.contains(" = sdiv ") || line.contains(" = srem ")) return false; // 未满足 closeLinearLoop 的要求，交回调用者处理
            expressions.put(line.substring(0,at),line.substring(at+3)); // 记下已算过的表达式及其结果
        } // 对 line 的处理结束，继续看下一项
        List<String> out = new ArrayList<>(); // 准备存放新生成的指令
        String run = ir.emit(out, "icmp slt i32 " + l.start() + ", " + l.limit()); // 判断左边是否小于右边
        out.add(l.index() + " = select i1 " + run + ", i32 " + l.limit() + ", i32 " + l.start()); // 用 select 根据条件选出要保留的值
        String n = ir.emit(out, "sub i32 " + l.index() + ", " + l.start()); // 计算循环下标减循环初值，结果记作 n
        for (String name : l.initial().keySet()) { // 逐个检查循环头里需要从上一轮传过来的值
            if (name.equals(l.index())) continue; // 如果 name 与循环下标相同，就跳过这一项
            Matcher update = BINARY.matcher(expressions.getOrDefault(l.next().get(name),"")); // 按整数二元运算的格式匹配，提取运算符和左右两项
            if (!update.matches()) return false; // 如果没有匹配到整数二元运算，就放弃这次改写
            String op = update.group(1), a = update.group(2), b = update.group(3); // 从匹配结果中分别取出运算符、左操作数、右操作数
            if (op.equals("add") && b.equals(name)) { b=a; a=name; } // 操作是 add 且 b 与 name 相同时，把 b 改为 a，把 a 改为 name
            if (!a.equals(name) || !(op.equals("add") || op.equals("sub"))) return false; // 如果 a 与 name 不同或不满足“操作是 add 或操作是 sub”，就放弃这次改写
            String delta; // 先留个位置，存整个循环累计要加上或减去的量
            if (b.equals(l.index())) { // 这里处理 b 与循环下标相同的情况
                String count = ir.emit(out,"zext i32 " + n + " to i64"); // 高位补零，把 n 从 i32 转为 i64
                String less = ir.emit(out,"sub i64 " + count + ", 1"); // 用 count 减去 1
                String pair = ir.emit(out,"mul i64 " + count + ", " + less); // 让 count 乘以 less
                String half = ir.emit(out,"lshr i64 " + pair + ", 1"); // 把 pair 右移 1 位，高位补零
                String series = ir.emit(out,"trunc i64 " + half + " to i32"); // 只保留低位，把 half 从 i64 转为 i32
                String base = ir.emit(out,"mul i32 " + n + ", " + l.start()); // 计算 n 乘循环初值，结果记作 base
                delta = ir.emit(out,"add i32 " + series + ", " + base); // 让 series 加上 base
            } else { // 另一种情况是每轮都加减同一个数
                if (expressions.containsKey(b) || l.initial().containsKey(b) || b.equals("undef")) return false; // 检查所需名字是否已经登记，有一项不合要求就放弃这次改写
                delta = ir.emit(out,"mul i32 " + n + ", " + b); // 让 n 乘以 b
            } // 这个分支到这里结束
            out.add(name + " = " + op + " i32 " + l.initial().get(name) + ", " + delta); // 把结果名和改写后的表达式拼成一条指令
        } // 对 name 的处理结束，继续看下一项
        out.add(l.head().lines.get(l.head().lines.size()-2)); // 收集新生成的指令，留给后面统一处理
        out.add("br label %" + successors(l.head()).get(1)); // 无条件跳到 successors 块
        l.head().lines = out; // 把整理后的指令写回循环头块
        blocks.remove(l.body().name); // 从块表移除已被替代的 l.body() 的标签
        return true; // 告诉调用者这次尝试成功了
    } // closeLinearLoop 处理完毕

    private static final Pattern INDEXED = Pattern.compile("(%\\w+) = getelementptr \\[\\d+ x (.+)\\], ptr ([^,]+), i32 0, i32 (.+)"); // 定义正则，后面用来识别带下标的地址

    private Map<String,String> indexStrides(BasicBlock body, String index, Set<String> phis, Set<String> locals) { // 找出随归纳变量按步长移动的地址
        Map<String,String> strides=new LinkedHashMap<>(); // 建表记录地址每轮移动的距离
        for (String line:body.lines) { // 逐行检查循环体的指令
            Matcher gep=INDEXED.matcher(line); // 尝试匹配带下标的地址
            if (!gep.matches()) continue; // 如果没有匹配到带下标的地址，就跳过这一项
            String base=gep.group(3), subscript=gep.group(4); // 取出从哪个地址出发，以及用哪个下标访问
            if (subscript.equals(index) && !locals.contains(base) && !phis.contains(base)) // 检查是否包含需要检查的内容
                strides.put(gep.group(1),gep.group(2)); // 直接用循环下标寻址，按指针名记下它指向的元素类型
            else if (strides.containsKey(base) && !locals.contains(subscript) && !phis.contains(subscript)) // 检查访问步长是否合适
                strides.put(gep.group(1),strides.get(base)); // 从已有地址继续算出的指针，沿用原来的元素类型
        } // 对 line 的处理结束，继续看下一项
        return strides; // 返回地址每轮移动的距离
    } // indexStrides 处理完毕

    private record Stream(String base, String type) {} // 描述共享基址和元素类型的访问序列
    private record LaneAddress(Stream stream, long delta, boolean bounded) {} // 保存访问序列、相对位移与界限证明
    private Map<String,LaneAddress> laneAddresses(Loop l, int step, String predicate, Set<String> locals) { // 记录相邻访问的基址、偏移和边界信息
        Map<String,LaneAddress> accesses=new LinkedHashMap<>(); // 建表记录各次内存访问
        if (step==0) return accesses; // 如果 step 为零，就返回 accesses
        long lo=Integer.MIN_VALUE, hi=Integer.MAX_VALUE; // 先按 i32 的完整范围算，后面再根据循环条件缩小
        Integer first=constant(l.start()), end=constant(l.limit()); // 分别尝试把这几个操作数解析成常量，不能确定时保留 null
        if (step==1 && predicate.equals("slt")) { // 这里处理 step 等于 1 且 predicate 与 “slt” 相同的情况
            hi=(end==null ? hi : end)-1; // 根据前面的值计算上界
            if (first!=null) lo=first; // 若 first 已经有值，就把 first 作为下界
        } else if (step==-1 && predicate.equals("sgt")) { // 这里处理 step 等于 -1 且 predicate 与 “sgt” 相同的情况
            lo=(end==null ? lo : end)+1; // 根据前面的值计算下界
            if (first!=null) hi=first; // 若 first 已经有值，就把 first 作为上界
        } else if (step==1 && predicate.equals("sle") && end!=null && end<Integer.MAX_VALUE) { // 检查结果是否会超出整数范围
            hi=end; // 把 end 作为上界
            if (first!=null) lo=first; // 若 first 已经有值，就把 first 作为下界
        } else if (step==-1 && predicate.equals("sge") && end!=null && end>Integer.MIN_VALUE) { // 检查有符号整数的下界
            lo=end; // 把 end 作为下界
            if (first!=null) hi=first; // 若 first 已经有值，就把 first 作为上界
        } // 这个分支到这里结束
        Map<String,Long> indices=new LinkedHashMap<>(); // 建表记录下标信息
        indices.put(l.index(),0L); // 记下下标信息，按循环下标查找
        for (String line:l.instructions()) { // 按原顺序检查循环体里的每条计算指令
            int eq=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            if (eq<0) continue; // 没有等号就没有新的定义，继续看下一条
            Matcher m=BINARY.matcher(line.substring(eq+3)); // 按整数二元运算的格式匹配，提取运算符和左右两项
            if (m.matches() && (m.group(1).equals("add") || m.group(1).equals("sub"))) { // 匹配到整数二元运算且操作是 add 或操作是 sub 时进入这个分支
                Long a=indices.get(m.group(2)); // 查找下标信息，用左操作数定位
                Integer b=constant(m.group(3)); // 检查右操作数能否直接读成整数常量
                if (a!=null && b!=null) // a 已经有值且 b 已经有值时，记下下标信息
                    indices.put(line.substring(0,eq),m.group(1).equals("add") ? a+b : a-b); // 记下下标信息
            } // 这个分支到这里结束
            Matcher g=INDEXED.matcher(line); // 尝试匹配带下标的地址
            if (!g.matches() || locals.contains(g.group(3)) || l.initial().containsKey(g.group(3))) continue; // 检查带下标的地址的格式和操作数，有一项不合要求就跳到下一轮
            Long d=indices.get(g.group(4)); // 查找下标信息，用下标定位
            if (d!=null) // d 已经有值时，记下各次内存访问，按结果指针查找
                accesses.put(g.group(1),new LaneAddress(new Stream(g.group(3),g.group(2)),d, // 记下各次内存访问，按结果指针查找
                        lo+d>=Integer.MIN_VALUE && hi+d<=Integer.MAX_VALUE)); // 两端加上偏移后都能放进 i32，中间的下标也就不会溢出
        } // 对 line 的处理结束，继续看下一项
        Set<Stream> direct=new HashSet<>(); // 用集合记录直接对应关系
        for (LaneAddress a:accesses.values()) if (a.delta==0) direct.add(a.stream); // 逐个取出 accesses 里保存的内容
        accesses.values().removeIf(a->!a.bounded && !direct.contains(a.stream)); // 按条件从 accesses.values() 中删去不再需要的项
        return accesses; // 返回各次内存访问
    } // laneAddresses 处理完毕

    void normalizeLoopTests(Map<String,BasicBlock> blocks) { // 将循环退出比较整理为后续可匹配的形式
        Map<String,String> inverse=Map.of("slt","sge","sgt","sle","sge","slt","sle","sgt"); // 建立这次改写用的对照表
        for (BasicBlock block:blocks.values()) { // 逐块找条件为假时才进入循环体的写法
            int last=block.lines.size()-1; // 用当前块的指令数减去 1，算出末项
            Matcher branch=COND.matcher(terminator(block)); // 尝试提取分支条件以及真、假两个去向
            if (last<1 || !branch.matches()) continue; // 如果 last 小于 1 或没有匹配到条件跳转，就跳过这一项
            BasicBlock back=blocks.get(branch.group(3)); // 找到条件不成立时会进入的块
            if (!terminator(back).equals("br label %"+block.name)) continue; // 检查块末跳转是否符合预期，满足条件时跳到下一轮
            String line=block.lines.get(last-1); // 取出当前块的指令中下标为 last-1 的那一行
            if (!line.startsWith(branch.group(1)+" = icmp ")) continue; // 检查匹配到的操作数是否符合要求，满足条件时跳到下一轮
            Matcher cmp=COMPARE.matcher(line.substring(line.indexOf(" = ")+3)); // 尝试提取比较方式和左右两个操作数
            if (!cmp.matches() || !inverse.containsKey(cmp.group(1))) continue; // 如果没有匹配到整数比较或 inverse 中没有比较方式，就跳过这一项
            block.lines.remove(last); // 从 block.lines 去掉 last
            String test=ir.emit(block.lines,"icmp "+inverse.get(cmp.group(1))+" i32 "+cmp.group(2)+", "+cmp.group(3)); // 按原来的比较方式生成新的判断结果
            block.lines.add("br i1 "+test+", label %"+back.name+", label %"+branch.group(2)); // 按条件把控制流接到真、假两个目标
        } // 对 block 的处理结束，继续看下一项
    } // normalizeLoopTests 处理完毕

    void peelDivisorLoops(Map<String,BasicBlock> blocks) { // 把开头几轮单独写出来，让循环变量做除数时能换成常量
        rebuildPredecessors(blocks); // 按当前的跳转目标重新登记每个基本块的前驱
        int budget=96; // 把剩余预算设为 96
        for (BasicBlock head:new ArrayList<>(blocks.values())) { // 在块表副本上逐块检查，允许中途增删原图里的块
            if (budget<12 || head.predecessors.size()!=2) continue; // 如果 budget 小于 12 或循环头的前驱并非恰好 2 个，就跳过这一项
            Matcher guard=COND.matcher(terminator(head)); // 尝试提取分支条件以及真、假两个去向
            if (!guard.matches()) continue; // 如果没有匹配到条件跳转，就跳过这一项
            BasicBlock body=blocks.get(guard.group(2)), done=blocks.get(guard.group(3)); // 条件成立进入循环体，否则直接结束
            Matcher test=COND.matcher(terminator(body)); // 尝试提取分支条件以及真、假两个去向
            if (body==head || body.predecessors.size()!=1 || !test.matches()) continue; // 如果 body 等于 head 或循环体的前驱并非恰好 1 个或没有匹配到条件跳转，就跳过这一项
            BasicBlock a=blocks.get(test.group(2)), b=blocks.get(test.group(3)); // 取出循环体末尾这个判断能走到的两个块
            BasicBlock latch=head.predecessors.contains(a)?a:b, stop=latch==a?b:a; // 看哪一块能回到循环头，另一块就是中途停止的出口
            if (latch.lines.size()!=2 || latch.predecessors.size()!=1 // 检查块的前驱和跳转关系
                    || !terminator(latch).equals("br label %"+head.name) // 更新完下标后必须直接回到循环头
                    || done.lines.size()!=1 || !terminator(done).startsWith("ret i32 ") // 也要检查结束块的指令数不是一个、这条指令不是整数返回
                    || stop.lines.size()!=1 || !terminator(stop).startsWith("ret i32 ")) continue; // 跳过本轮剩下的代码，继续下一轮
            if (!head.predecessors.contains(latch)) continue; // 确认更新下标的这个块确实能跳回循环头
            BasicBlock pre=head.predecessors.get(head.predecessors.get(0)==latch?1:0); // 取出对应的前驱，检查从哪里进入当前块
            if (!terminator(pre).equals("br label %"+head.name)) continue; // 检查块末跳转是否符合预期，满足条件时跳到下一轮
            String phi=head.lines.get(0); // 取出第一条指令，检查块头的合流值
            if (!phi.contains(" = phi i32 ")) continue; // 如果 phi 中没有 “= phi i32”，就跳过这一项
            String index=phi.substring(0,phi.indexOf(" = ")); // 取等号左侧定义的结果名
            String first=edgeValue(phi,pre.name), back=edgeValue(phi,latch.name); // 读出 phi 的两个来源，第一次从入口来，以后从循环尾来
            if (first==null || back==null || constant(first)==null) continue; // 如果 first 还没确定或 back 还没确定或 first 的整数值还没确定时，跳过这一项
            String stepLine=latch.lines.get(0); // 取出第一条指令
            if (!stepLine.startsWith(back+" = ")) continue; // 检查步长和循环方向，满足条件时跳到下一轮
            Matcher update=BINARY.matcher(stepLine.substring(stepLine.indexOf(" = ")+3)); // 按整数二元运算的格式匹配，提取运算符和左右两项
            if (!update.matches() || !update.group(2).equals(index)) continue; // 如果没有匹配到整数二元运算或左操作数与 index 不同，就跳过这一项
            Integer step=constant(update.group(3)); // 检查右操作数能否直接读成整数常量
            if (step==null || step==0) continue; // 如果 step 还没确定或 step 为零，就跳过这一项
            if (update.group(1).equals("sub")) step=-step; // 若操作是 sub，就把每轮的步长设为 -step
            else if (!update.group(1).equals("add")) continue; // 如果操作不是 add，就跳过这一项
            List<String> before=head.lines.subList(1,head.lines.size()-1); // 单独取出末尾跳转之前的计算
            List<String> inside=body.lines.subList(0,body.lines.size()-1); // 单独取出末尾跳转之前的计算
            Set<String> local=new LinkedHashSet<>(List.of(index,back)); // 复制 List.of(index,back)，后面的修改只影响这份副本
            boolean safe=true, useful=false; // 分开检查能否安全复制，以及复制后有没有常量除法可优化
            for (List<String> part:List.of(before,inside)) for (String line:part) { // 逐个处理这几个候选项
                int eq=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
                if (eq<0 || !reusable(line.substring(eq+3))) { safe=false; break; } // 这行没有定义新值或这条计算不能直接复用时，把 safe 标为假，停止这次查找
                local.add(line.substring(0,eq)); // 把当前结果加入 local
                Matcher op=BINARY.matcher(line.substring(eq+3)); // 按整数二元运算的格式匹配，提取运算符和左右两项
                if (op.matches() && (op.group(1).equals("srem") || op.group(1).equals("sdiv")) // 检查整数二元运算的格式和操作数
                        && op.group(3).equals(index)) useful=true; // 把 useful 标为真
            } // 对 line 的处理结束，继续看下一项
            if (!safe || !useful || local.contains(terminator(done).substring(8)) // 检查块末跳转是否符合预期
                    || local.contains(terminator(stop).substring(8))) continue; // 跳过本轮剩下的代码，继续下一轮
            int cost=before.size()+inside.size()+2, limit=Math.min(16,budget/cost); // 每轮按指令条数计费，预算够用也最多拆出 16 轮
            int value=constant(first); // 检查 first 能否直接读成整数常量
            BasicBlock previous=pre; // 把 pre 作为已有结果
            Map<String,BasicBlock> prefix=new LinkedHashMap<>(); // 建表记录前缀部分
            for (int n=0;n<limit && value!=0 && value!=-1;n++,value+=step) { // 逐轮代入确定的除数，遇到 0 或 -1 就把余下的交给原循环
                BasicBlock check=new BasicBlock("p6check"+ir.nextOptimized++), run=new BasicBlock("p6try"+ir.nextOptimized++); // 为不同的执行路径分别创建基本块
                prefix.put(check.name,check); // 记下前缀部分，按检查块的标签查找
                prefix.put(run.name,run); // 记下前缀部分，按 run 的标签查找
                Map<String,String> names=new LinkedHashMap<>(); // 建表记录原名和新值的对应关系
                names.put(index,Integer.toString(value)); // 记住原名字对应的新值，改写后续引用时直接查表
                names.put("%"+body.name,"%"+run.name); // 记住原名字对应的新值，改写后续引用时直接查表
                names.put("%"+latch.name,"%"+head.name); // 记住原名字对应的新值，改写后续引用时直接查表
                for (String dest:local) if (!dest.equals(index) && !dest.equals(back)) names.put(dest,ir.fresh()); // 从 local 中逐个取出 dest
                for (String line:before) check.lines.add(renameValues(line,names)); // 从更新前的值中逐个取出 line，复制这条指令，同时换成当前路径的新名字
                check.lines.add(renameValues(terminator(head),names)); // 复制这条指令，同时换成当前路径的新名字
                for (String line:inside) run.lines.add(renameValues(line,names)); // 从循环内部的成员中逐个取出 line，复制这条指令，同时换成当前路径的新名字
                run.lines.add(renameValues(terminator(body),names)); // 复制这条指令，同时换成当前路径的新名字
                previous.lines.set(previous.lines.size()-1,renameValues(terminator(previous),Map.of("%"+head.name,"%"+check.name))); // 修改原指令引用的名字，保持定义和使用一致
                previous=run; // 把 run 作为已有结果
                budget-=cost; // 从剩余的额度中扣除本次用量
            } // 本轮处理完，更新 n 再检查循环条件
            if (prefix.isEmpty()) continue; // 如果前缀部分为空，就跳过这一项
            head.lines.set(0,index+" = phi i32 [ "+value+", %"+previous.name+" ], [ "+back+", %"+latch.name+" ]"); // 为每条来边列出对应的值，运行时只取其中一个
            if (inside.size()==2 && inside.get(1).startsWith(test.group(1)+" = ")) // 检查数量和结构限制
                ir.divisors.attach(prefix,previous,head,stop,index,value,step,local,before,inside,stop==a); // 检查余数测试，接入按组试除的控制流
            Map<String,BasicBlock> ordered=new LinkedHashMap<>(); // 建表记录调整后的基本块顺序
            for (BasicBlock block:blocks.values()) { // 按原来的块顺序重排，把拆出来的几轮插到相应位置
                if (block==head) ordered.putAll(prefix); // 若 block 等于 head，就把 prefix 合并进 ordered
                ordered.put(block.name,block); // 按新的先后顺序放入 block
            } // 对 block 的处理结束，继续看下一项
            blocks.clear(); // 先清空旧的块表，马上按新顺序放回
            blocks.putAll(ordered); // 用新顺序重建块表
            rebuildPredecessors(blocks); // 按当前的跳转目标重新登记每个基本块的前驱
        } // 对 head 的处理结束，继续看下一项
    } // peelDivisorLoops 处理完毕

    private void forwardNeighbor(Map<String,BasicBlock> blocks,Loop l,String predicate,int step, // 查找可由相邻迭代复用的读写结果
                                 Set<String> locals) { // locals 列出循环体里才算出来的名字，用来排除会变的基址
        if (l.start().equals("undef") || l.limit().equals("undef")) return; // 如果循环初值与 “undef” 相同或循环边界与 “undef” 相同，就提前返回
        record Access(String base,String type,int offset) {} // 标记相邻访问的对象、类型和偏移
        Map<String,Integer> offsets=new LinkedHashMap<>(); // 建表记录相对起点的偏移
        offsets.put(l.index(),0); // 记下相对起点的偏移，按循环下标查找
        Map<String,Access> ptrs=new LinkedHashMap<>(); // 建表记录指针信息
        Map<Access,String> reads=new LinkedHashMap<>(); // 建表记录读取信息
        record Write(String ptr,String value) {} // 记录一次写入的目的指针与值
        List<Write> writes=new ArrayList<>(); // 准备存放写入信息
        for (String line:l.instructions()) { // 按原顺序检查循环体里的每条计算指令
            Matcher w=WRITE32.matcher(line); // 尝试匹配整数写入
            if (w.matches()) { // 匹配到整数写入，接着检查它的操作数
                writes.add(new Write(w.group(2),w.group(1))); // 收集写入信息，留给后面统一处理
                continue; // 跳过本轮剩下的代码，继续下一轮
            } // 这一类指令的匹配处理完成
            int at=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            if (at<0 || line.contains(" = call ")) return; // 如果这行没有定义新值或 line 中有 “= call”，就提前返回
            Matcher g=INDEXED.matcher(line),r=READ32.matcher(line),op=BINARY.matcher(line.substring(at+3)); // 分别匹配带下标的地址和整数读取和整数二元运算
            if (g.matches() && g.group(2).equals("i32") && !locals.contains(g.group(3)) // 检查带下标的地址的格式和操作数
                    && !l.initial().containsKey(g.group(3)) && offsets.containsKey(g.group(4))) { // 基址不能是循环带回来的值，下标相对 i 的偏移也得已知
                String type=line.substring(line.indexOf("getelementptr ")+14,line.indexOf(", ptr ")); // 从 line 截出类型
                ptrs.put(g.group(1),new Access(g.group(3),type,offsets.get(g.group(4)))); // 记下指针信息，按结果指针查找
            } else if (writes.isEmpty() && r.matches() && ptrs.containsKey(r.group(2))) { // 这里处理写入信息为空且匹配到整数读取且 ptrs 中有读取地址的情况
                reads.putIfAbsent(ptrs.get(r.group(2)),r.group(1)); // 还没登记过才添加，已有记录不覆盖
            } else if (op.matches() && (op.group(1).equals("add") || op.group(1).equals("sub"))) { // 匹配到整数二元运算且操作是 add 或操作是 sub 时进入这个分支
                Integer x=offsets.get(op.group(2)),y=constant(op.group(3)); // 左边查相对 i 的偏移，右边看能否读出常量
                if (x!=null && y!=null) // x 已经有值且 y 已经有值时，记下相对起点的偏移
                    offsets.put(line.substring(0,at),op.group(1).equals("sub")?x-y:x+y); // 记下相对起点的偏移
            } // 这个分支到这里结束
        } // 对 line 的处理结束，继续看下一项
        String carried=null,stored=null; // 分别记下准备跨轮复用的读取结果和本轮写入的值
        Access written=null; // 先用 null 表示 written 还没确定
        MemoryFlow flow=null; // 先用 null 表示 flow 还没确定
        outer: for (int i=writes.size()-1;i>=0;i--) { // 用 i 从后往前检查，先看后面的结果再找前面的来源
            Write w=writes.get(i); // 查找写入信息，用 i 定位
            Access a=ptrs.get(w.ptr); // 查找指针信息，用 w.ptr 定位
            if (a==null || w.value.equals("undef")) continue; // 如果 a 还没确定或 w.value 与 “undef” 相同，就跳过这一项
            String read=reads.get(new Access(a.base,a.type,a.offset-step)); // 查找读取信息
            if (read==null) continue; // read 还没确定时，跳过这一项
            for (int j=i+1;j<writes.size();j++) { // 用 j 逐项遍历写入信息
                if (flow==null) flow=new MemoryFlow(blocks.values()); // 若 flow 还没确定时，分析地址关系和读取可复用的到达值
                if (!flow.separate(flow.root(w.ptr),flow.root(writes.get(j).ptr))) continue outer; // 如果 separate 的检查未通过，就直接检查下一个外层候选
            } // 本轮处理完，更新 j 再检查循环条件
            carried=read; // 把 read 作为当前的 carried
            stored=w.value; // 取出 w.value，作为 stored
            written=a; // 把 a 作为当前的 written
            break; // 退出这层循环，不再检查后面的项
        } // 本轮处理完，更新 i 再检查循环条件
        String previous=carried; // 把 carried 作为已有结果
        if (previous==null) return; // previous 还没确定时，提前返回
        int delta=written.offset-step; // 用 written.offset 减去 step
        List<String> pre=l.before().lines; // 取出前置块中待处理的指令列表
        String end=pre.remove(pre.size()-1); // 移除 pre.size()-1，把取出的内容留给 end
        String pos=l.start(); // 从初值表查找循环起始下标
        if (delta!=0) pos=ir.emit(pre,"add i32 "+pos+", "+delta); // 若 delta 不为零，就让 pos 加上 delta
        String ptr=ir.emit(pre,"getelementptr "+written.type+", ptr "+written.base+", i32 0, i32 "+pos); // 按元素类型和下标算地址，暂时不读写内存
        if (!l.body().name.equals(ir.flow.firstSuccessor(l.head(),l.before()))) { // 检查循环头与相邻块的关系
            String safe=ir.fresh(); // 分配一个新的 %p6opt 名字，避免和原有结果冲突
            List<String> entry=blocks.get("entry").lines; // 取出 blocks.get("entry") 中待处理的指令列表
            entry.add(0,"store i32 0, ptr "+safe); // 把这次更新的结果写回目标地址
            entry.add(0,safe+" = alloca i32"); // 为临时数据分配局部空间
            String take=ir.emit(pre,"icmp "+predicate+" i32 "+l.start()+", "+l.limit()); // 按原来的比较方式生成新的判断结果
            ptr=ir.emit(pre,"select i1 "+take+", ptr "+ptr+", ptr "+safe); // 用 select 根据条件取值，结果记作 ptr
        } // 这个分支到这里结束
        String first=ir.emit(pre,"load i32, ptr "+ptr); // 从 ptr 指向的位置读出保存的值
        pre.add(end); // 把 end 加入 pre
        l.body().lines.removeIf(line->line.startsWith(previous+" = ")); // 按条件从 l.body().lines 中删去不再需要的项
        int i=l.initial().size(); // 统计循环初值的数量
        l.head().lines.add(i,previous+" = phi i32 [ "+first+", %"+l.before().name+" ], [ "+stored+", %"+l.body().name+" ]"); // 把初次进入和回跳时的值合到一起
        l.initial().put(previous,first); // 在 l.initial() 中记录 previous 对应 first
        l.next().put(previous,stored); // 在 l.next() 中记录 previous 对应 stored
        locals.remove(previous); // 从 locals 去掉 previous
        delayNeighbor(blocks,l,previous,locals); // 重排加法链，让上轮结果尽量晚地参与
    } // forwardNeighbor 处理完毕

    private void delayNeighbor(Map<String,BasicBlock> blocks,Loop l,String previous,Set<String> locals) { // 重排加法链，让上轮结果尽量晚地参与
        Map<String,Integer> uses=new LinkedHashMap<>(); // 建表记录每个结果被使用的次数
        for (BasicBlock b:blocks.values()) for (String line:b.lines) { // 逐块逐行检查函数里的指令
            int at=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            Matcher m=REGISTER.matcher(at<0?line:line.substring(at+3)); // 准备找出这段文字里所有以 % 开头的名字
            while (m.find()) uses.merge(m.group(),1,Integer::sum); // 在这条指令里继续查找寄存器名
        } // 对 line 的处理结束，继续看下一项
        String state=previous; // 把 previous 作为状态变量
        List<String> terms=new ArrayList<>(); // 准备存放参与计算的各项
        Set<String> removed=new LinkedHashSet<>(); // 用集合记录已经删除的项
        for (String line:l.instructions()) { // 按原顺序检查循环体里的每条计算指令
            int at=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            if (at<0) continue; // 没有等号就没有新的定义，继续看下一条
            Matcher m=BINARY.matcher(line.substring(at+3)); // 按整数二元运算的格式匹配，提取运算符和左右两项
            if (!m.matches() || !m.group(1).equals("add")) continue; // 如果没有匹配到整数二元运算或操作不是 add，就跳过这一项
            String left=m.group(2),right=m.group(3); // 从匹配结果中分别取出左操作数、右操作数
            if (!state.equals(left) && !state.equals(right)) continue; // 如果 state 与 left 不同且 state 与 right 不同，就跳过这一项
            if (!state.equals(previous)) removed.add(state); // 若 state 与 previous 不同，就把 state 加入 removed
            terms.add(state.equals(left)?right:left); // 收集参与计算的各项，留给后面统一处理
            state=line.substring(0,at); // 取等号左侧定义的结果名
            if (uses.getOrDefault(state,0)!=1) break; // 检查结果是否还有其他用途，满足条件时停止这次查找
        } // 对 line 的处理结束，继续看下一项
        if (terms.size()<2) return; // 如果参与计算的各项的数量小于 2，就提前返回
        List<String> out=new ArrayList<>(); // 准备存放新生成的指令
        for (String line:l.body().lines) { // 逐行检查循环体的指令
            int at=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            String dest=at<0?"":line.substring(0,at); // 按“这行没有定义新值”的判断结果选择目标的取值
            if (removed.contains(dest)) continue; // 如果 removed 中有 dest，就跳过这一项
            if (dest.equals(state)) { // 这里处理 dest 与 state 相同的情况
                String sum=terms.get(0); // 用 0 在参与计算的各项里查找对应项
                for (int i=1;i<terms.size();i++) { // 用 i 逐项遍历参与计算的各项
                    sum=ir.emit(out,"add i32 "+sum+", "+terms.get(i)); // 把两项加起来，结果记作 sum
                    locals.add(sum); // 把 sum 加入 locals
                } // 本轮处理完，更新 i 再检查循环条件
                line=dest+" = add i32 "+sum+", "+previous; // 把结果名和右侧计算拼成一条新的 IR 指令
            } // 这个分支到这里结束
            out.add(line); // 把这条指令原样加入新列表
        } // 对 line 的处理结束，继续看下一项
        locals.removeAll(removed); // 从 locals 中去掉已经排除的那些项
        l.body().lines=out; // 把整理后的指令写回循环体块
    } // delayNeighbor 处理完毕

    private boolean shortRemainder(BasicBlock body) { // 检查体内是否有范围较小的余数运算
        if (body.lines.stream().noneMatch(s->s.contains(" = srem "))) return false; // 检查是否包含需要检查的内容，满足条件时返回假
        Map<String,Span> values=new LinkedHashMap<>(ir.privateLoads); // 复制 ir.privateLoads，后面的修改只影响这份副本
        for (String line:body.lines) { // 逐行检查循环体的指令
            int at=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            if (at<0) continue; // 没有等号就没有新的定义，继续看下一条
            String rhs=line.substring(at+3); // 跳过等号和空格，只保留右侧的计算内容
            Matcher rem=BINARY.matcher(rhs); // 按整数二元运算的格式匹配，提取运算符和左右两项
            if (rem.matches() && rem.group(1).equals("srem")) { // 匹配到整数二元运算且操作是 srem 时进入这个分支
                Integer d=constant(rem.group(3)); // 检查右操作数能否直接读成整数常量
                if (d!=null && d>1 && Span.get(values,rem.group(2)).magnitude()<2L*d) return true; // 检查数据的最大绝对值，匹配成功就返回真
            } // 这个分支到这里结束
            values.putIfAbsent(line.substring(0,at),Span.infer(values,rhs)); // 还没登记过才添加，已有记录不覆盖
        } // 对 line 的处理结束，继续看下一项
        return false; // 返回假，表示这个条件不成立
    } // shortRemainder 处理完毕

    record OffsetLoad(String load,String op,String offset,boolean right) { // 描述数组加载参与加减偏移后的形式
        Span at(Span range,Integer first) { // 根据初始偏移推导调整后的值域
            if (range==null || first==null) return null; // 如果 range 还没确定或 first 还没确定时，返回 null
            if (op.equals("add")) return Span.of(range.lo()+first,range.hi()+first); // 如果操作是 add，就提前返回
            return right?Span.of(first-range.hi(),first-range.lo()):Span.of(range.lo()-first,range.hi()-first); // 按“标记 right 为真”的判断结果选择结果的取值
        } // at 处理完毕
    } // OffsetLoad 的定义到这里结束
    OffsetLoad adjustedLoad(Loop l,Winner w) { // 匹配极值候选中的读取及其加减偏移
        if (l.instructions().size()!=7) return null; // 如果循环体内的指令数不等于 7，就返回 null
        for (String line:l.instructions()) { // 按原顺序检查循环体里的每条计算指令
            if (!line.startsWith(w.candidate()+" = ")) continue; // 只找定义候选值的那条指令
            Matcher op=BINARY.matcher(line.substring(w.candidate().length()+3)); // 按整数二元运算的格式匹配，提取运算符和左右两项
            if (!op.matches() || !(op.group(1).equals("add") || op.group(1).equals("sub"))) return null; // 如果没有匹配到整数二元运算或不满足“操作是 add 或操作是 sub”，就返回 null
            for (int j=2;j<=3;j++) { // 循环变量 j 从 2 开始，j 不超过 3 时继续
                String v=op.group(j),d=op.group(5-j); // 从匹配结果中分别取出 op 匹配的内容、op 匹配的内容
                if (!d.equals(l.index()) && constant(d)==null) continue; // 如果 d 与循环下标不同且 d 的整数值还没确定时，跳过这一项
                for (String def:l.instructions()) { // 按原顺序检查循环体里的每条计算指令
                    Matcher r=READ32.matcher(def); // 尝试匹配整数读取
                    if (r.matches() && r.group(1).equals(v)) return new OffsetLoad(v,op.group(1),d,j==3); // 如果匹配到整数读取且读出的结果名与 v 相同，就提前返回
                } // 对 def 的处理结束，继续看下一项
            } // 本轮处理完，更新 j 再检查循环条件
        } // 对 line 的处理结束，继续看下一项
        return null; // 没有找到合适的结果，交给调用者尝试其他办法
    } // adjustedLoad 处理完毕

    private static Span fixedProgression(Integer start,Integer end,int step,boolean inclusive) { // 推导已知起点、界与步长覆盖的区间
        if (start==null || end==null || step==0) return null; // 如果 start 还没确定或 end 还没确定或 step 为零，就返回 null
        long distance=step>0?(long)end-start:(long)start-end; // 根据条件在 (long)end-start 和 (long)start-end 中选一个
        if (inclusive) distance++; // 若比较条件包括等号，就把间距加一
        if (distance<=0) return null; // 如果 distance 不超过 0，就返回 null
        long width=Math.abs((long)step); // 取绝对值，确定每批处理的项数
        long count=1+(distance-1)/width; // 根据前面的值计算次数
        long after=start+count*step; // 用 start 加上 count*step
        if (after<Integer.MIN_VALUE || after>Integer.MAX_VALUE) return null; // 如果 after 小于整数下限或 after 大于整数上限，就返回 null
        return new Span(Math.min(start,after),Math.max(start,after)); // 把各项信息合成 Span 返回
    } // fixedProgression 处理完毕

    private static boolean smallShiftedRemainder(BasicBlock body,String index,Span range) { // 判断偏移后的下标取余能否利用已知界
        Map<String,Span> shifts=new LinkedHashMap<>(); // 建表记录移位量
        for (String line:body.lines) { // 逐行检查循环体的指令
            int at=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            if (at<0) continue; // 没有等号就没有新的定义，继续看下一条
            Matcher m=BINARY.matcher(line.substring(at+3)); // 按整数二元运算的格式匹配，提取运算符和左右两项
            if (!m.matches()) continue; // 如果没有匹配到整数二元运算，就跳过这一项
            Integer k=constant(m.group(3)); // 检查右操作数能否直接读成整数常量
            if (k==null) continue; // k 还没确定时，跳过这一项
            String x=m.group(2); // 从匹配结果中取出左操作数
            if (index.equals(x) && (m.group(1).equals("add") || m.group(1).equals("sub"))) { // 这里处理 index 与 x 相同且操作是 add 或操作是 sub 的情况
                long offset=m.group(1).equals("sub")?-(long)k:k; // 操作是 sub 时取 -(long)k，否则取 k
                shifts.put(line.substring(0,at),Span.of(range.lo()+offset,range.hi()+offset)); // 记下移位量
            } else if (m.group(1).equals("srem") && shifts.containsKey(x) // 检查数据的最大绝对值
                    && shifts.get(x).magnitude()<2*Math.abs((long)k)) return true; // 返回真，表示这个条件成立
        } // 对 line 的处理结束，继续看下一项
        return false; // 返回假，表示这个条件不成立
    } // smallShiftedRemainder 处理完毕

    void transformLoops(Map<String, BasicBlock> blocks, Map<String,Span> bounds, boolean sink) { // 识别循环、尝试专门变换并构造展开与收尾
        rebuildPredecessors(blocks); // 按当前的跳转目标重新登记每个基本块的前驱
        SmallLoops small=new SmallLoops(ir); // 对成本可控的小循环生成直线指令
        WinnerReuse winners=new WinnerReuse(ir); // 跟踪跨轮保留的极值、位置和对应数组
        List<BasicBlock> original = new ArrayList<>(blocks.values()); // 先复制块列表，遍历时就可以安全地增删原图中的块
        for (int cursor=0;cursor<original.size();cursor++) { // 用 cursor 逐项遍历原来的内容
            BasicBlock header=original.get(cursor); // 查找原来的内容，用 cursor 定位
            if (!blocks.containsKey(header.name) || header.predecessors.size() != 2) continue; // 如果 blocks 中没有头部的标签或头部的前驱并非恰好 2 个，就跳过这一项
            Matcher branch = Pattern.compile("br i1 (%[A-Za-z0-9_]+), label %([^,]+), label %(.+)") // 按指令格式识别跳转目标
                    .matcher(header.lines.get(header.lines.size() - 1)); // 用刚才的跳转格式匹配循环头最后一行
            if (!branch.matches()) continue; // 如果没有匹配到模式 branch，就跳过这一项
            BasicBlock body = blocks.get(branch.group(2)); // 按跳转目标找循环体
            if (body == header || body.predecessors.size() != 1 || !successors(body).equals(List.of(header.name))) continue; // 检查块的前驱和跳转关系，有一项不合要求就跳到下一轮
            BasicBlock preheader = header.predecessors.get(0) == body ? header.predecessors.get(1) : header.predecessors.get(0); // 两个前驱里，去掉从循环体回来的那个，剩下的就是入口
            if (!header.predecessors.contains(body) || !successors(preheader).equals(List.of(header.name))) continue; // 检查块的前驱和跳转关系，有一项不合要求就跳到下一轮
            if (body.lines.size() > 100) continue; // 如果循环体有超过 100 条指令，就跳过这一项
            Map<String, String> initial = new LinkedHashMap<>(), next = new LinkedHashMap<>(); // 分别记录从循环外传入的初值、下一轮使用的值
            String comparison = null; // 暂时还没有找到比较表达式
            boolean eligible = true; // 把 eligible 标为真
            for (int i = 0; i < header.lines.size() - 1; i++) { // 头里的 phi 告诉我们第一次从哪个值开始，下一轮又接着哪个值算
                String line = header.lines.get(i); // 取出头部的指令中下标为 i 的那一行
                if (line.contains(" = phi i32 ")) { // 这里处理 line 中有 “= phi i32”的情况
                    String name = line.substring(0, line.indexOf(" = ")); // 取等号左侧定义的结果名
                    Matcher input = INCOMING.matcher(line); // 尝试匹配 phi 的值和来源块
                    while (input.find()) { // 在这条指令里继续查找 phi 的值和来源块
                        if (input.group(2).equals(preheader.name)) initial.put(name, input.group(1)); // 若来源块与前置块的标签相同，就把 name 对应的值更新为输入值
                        if (input.group(2).equals(body.name)) next.put(name, input.group(1)); // 若来源块与循环体的标签相同，就把 name 对应的值更新为输入值
                    } // 重新检查循环条件，决定是否继续
                    if (!initial.containsKey(name) || !next.containsKey(name)) eligible = false; // 若 initial 中没有 name 或 next 中没有 name，就把 eligible 标为假
                } else if (line.startsWith(branch.group(1) + " = icmp ")) comparison = line.substring(line.indexOf(" = ") + 3); // 检查匹配到的操作数是否符合要求，符合条件时跳过等号和空格，只保留右侧的计算内容
                else eligible = false; // 把 eligible 标为假
            } // 本轮处理完，更新 i 再检查循环条件
            if (!eligible || comparison == null) continue; // 如果标记 eligible 为假或 comparison 还没确定时，跳过这一项
            Matcher condition = COMPARE.matcher(comparison); // 尝试提取比较方式和左右两个操作数
            if (!condition.matches()) continue; // 如果没有匹配到整数比较，就跳过这一项
            String predicate = condition.group(1), induction = condition.group(2), limit = condition.group(3); // 从匹配结果中分别取出比较方式、左操作数、右操作数
            if (initial.containsKey(limit)) continue; // 如果 initial 中有 limit，就跳过这一项

            if (!initial.containsKey(induction)) continue; // 如果 initial 中没有 induction，就跳过这一项
            String update = null; // 暂时还没有找到更新值
            Set<String> bodyDefinitions = new HashSet<>(); // 用集合记录循环体内定义的名字
            for (String line : body.lines) { // 顺着回边值寻找更新指令，判断下标每轮加多少或减多少
                int equals = line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
                if (equals >= 0) bodyDefinitions.add(line.substring(0, equals)); // 若这行定义了新值，就收集循环体内定义的名字，留给后面统一处理
                if (line.startsWith(next.get(induction) + " = ")) update = line.substring(line.indexOf(" = ") + 3); // 找到产生下一轮下标的指令，截取等号右边的更新表达式
            } // 对 line 的处理结束，继续看下一项
            if (bodyDefinitions.contains(limit) || update == null) continue; // 如果 bodyDefinitions 中有 limit 或 update 还没确定时，跳过这一项
            Matcher addition = BINARY.matcher(update); // 按整数二元运算的格式匹配，提取运算符和左右两项
            if (!addition.matches() || !addition.group(2).equals(induction)) continue; // 如果没有匹配到整数二元运算或左操作数与 induction 不同，就跳过这一项
            String stride=addition.group(3); // 从匹配结果中取出右操作数
            Integer increment=constant(stride); // 检查 stride 能否直接读成整数常量
            boolean dynamic=increment==null; // 判断 increment 还没确定
            boolean increasing=predicate.equals("slt") || predicate.equals("sle"); // 小于或小于等于上界，按递增循环分析
            boolean decreasing=predicate.equals("sgt") || predicate.equals("sge"); // 大于或大于等于下界，按递减循环分析
            if (!increasing && !decreasing) continue; // 相等或不等无法直接确定前进方向，跳过
            int step=0; // 把每轮的步长设为 0
            if (dynamic) { // 步长是运行时的变量，先确认它在循环中不会改变
                if (!stride.startsWith("%") || bodyDefinitions.contains(stride) || initial.containsKey(stride) // 检查访问步长是否合适
                        || !addition.group(1).equals("add") || body.lines.size()>16) continue; // 跳过本轮剩下的代码，继续下一轮
            } else { // 步长是常量时，直接算出带正负号的步长
                if (addition.group(1).equals("sub")) step=-increment; // 若操作是 sub，就把每轮的步长设为 -increment
                else if (addition.group(1).equals("add")) step=increment; // 若操作是 add，就把 increment 作为每轮的步长
                if ((increasing && step<=0) || (decreasing && step>=0)) continue; // 如果循环下标逐次增大且 step 不超过 0 或循环下标逐次减小且 step 至少为 0，就跳过这一项
            } // 另一种情况也处理完毕
            Integer start=constant(initial.get(induction)); // 检查这个操作数能否直接读成整数常量
            if (sink) { // 先看能否少写几个位置。若提前改成向量写入，原来的单个写入就很难辨认
                if (!dynamic && start!=null && initial.size()==1 // 检查循环边界和步进条件
                        && new SparseResult(ir).apply(blocks,new Loop(preheader,header,body,initial,next,induction,limit), // 另外还要判断 apply 返回真
                                blocks.get(branch.group(3)),step,predicate.endsWith("e"),bodyDefinitions)) // 带上退出块、步长、是否包含端点和循环体定义的变量
                    rebuildPredecessors(blocks); // 按当前的跳转目标重新登记每个基本块的前驱
                else if (!dynamic && start!=null && initial.size()==1) // 检查数量和结构限制
                    new RepeatCells(ir).apply(blocks,new Loop(preheader,header,body,initial,next,induction,limit), // 验证读写形状，合并可等价重复的单元更新
                            blocks.get(branch.group(3)),step,predicate.endsWith("e")); // 让它按实际步长和边界判断哪些数组元素会被反复更新
                continue; // 跳过本轮剩下的代码，继续下一轮
            } // 对 sink 成立时的处理到这里结束
            if (!dynamic && start!=null && step!=0 && initial.size()==2 // 到这里才开始考虑增量维护、复用极值和展开等方案
                    && new IncrementalFold(ir,new Loop(preheader,header,body,initial,next,induction,limit)) // 另外还要判断 expand 的检查通过
                    .expand(blocks,blocks.get(branch.group(3)),step,predicate.equals("sle") || predicate.equals("sge"))) // 尝试展开累积过程，比较符带等号时最后一个下标也要算
                rebuildPredecessors(blocks); // 按当前的跳转目标重新登记每个基本块的前驱
            if (!dynamic && start!=null && constant(limit)!=null && initial.size()==3) { // 检查循环边界和步进条件
                Loop scan=new Loop(preheader,header,body,initial,next,induction,limit); // 把入口、头、体和跨轮状态装在一起，方便后面分析
                BasicBlock cold=winners.split(blocks,scan,blocks.get(branch.group(3)),step,predicate.endsWith("e")); // 把参数列表拆成单个参数
                if (cold!=null) { // 这里处理 cold 已经有值的情况
                    original.add(cold); // 把 cold 加入 original
                    rebuildPredecessors(blocks); // 按当前的跳转目标重新登记每个基本块的前驱
                    continue; // 跳过本轮剩下的代码，继续下一轮
                } // 这个分支到这里结束
            } // 这个分支到这里结束
            if (!dynamic && start!=null && small.emit(blocks, // 检查循环边界和步进条件
                    new Loop(preheader,header,body,initial,next,induction,limit),step, // 把循环各块、初值和更新关系打包，再传入步长
                    predicate.equals("sle") || predicate.equals("sge"),branch.group(3),ir.privateLoads,bounds)) { // 告诉它最后一项算不算、从哪里退出，以及已有的读取范围
                rebuildPredecessors(blocks); // 按当前的跳转目标重新登记每个基本块的前驱
                continue; // 跳过本轮剩下的代码，继续下一轮
            } // 这个分支到这里结束
            boolean counted=step==1 && predicate.equals("slt") && start!=null && start>=0; // 识别从非负数开始、每次加一且条件是 i < 上界的循环
            Span progress=fixedProgression(start,constant(limit),step,predicate.equals("sle") || predicate.equals("sge")); // 推导已知起点、界与步长覆盖的区间
            if (progress!=null && !smallShiftedRemainder(body,induction,progress)) progress=null; // 检查所需信息是否齐全，符合条件时把 progress 改为空值
            if (progress==null && counted) progress=Span.COUNT; // progress 还没确定且标记 counted 为真时更新 progress
            if (progress!=null) bounds.put(induction,progress); // 若 progress 已经有值，就记下 induction 的取值范围，供后续判断使用

            if ((step==1 && increasing) || (step==-1 && decreasing)) { // 步长为正一或负一且符合比较方向时，才试下面几种算法
                Loop loop = new Loop(preheader, header, body, initial, next, induction, limit); // 把入口、头、体和跨轮状态装在一起，方便后面分析
                boolean inclusive=predicate.equals("sle") || predicate.equals("sge"); // 比较带等号时，正好等于边界的那轮也会执行
                if ((step==1 && !inclusive && closeLinearLoop(blocks, loop)) || ir.vectors.vectorize(blocks,loop,inclusive,step<0) // 先尝试用公式一次算完，不适用时再尝试四路向量化
                        || ir.vectors.vectorizeChain(blocks,loop,inclusive,step<0) // 如果还没成功，再看一串相互依赖的计算能否一起向量化
                        || (step==1 && !inclusive && new CyclicAccess(ir).split(blocks,loop))) { // 最后对正向且不含上界的循环，试着把循环访问拆成连续的几段
                    rebuildPredecessors(blocks); // 上面有一种方法改了跳转，就按新路径重算每个块的前驱
                    continue; // 这个循环已经改写成功，无需再按旧结构展开它
                } // 这个分支到这里结束
                Integer trips=constant(limit); // 检查 limit 能否直接读成整数常量
                if (step==1 && !inclusive && start!=null && start==0 && trips!=null) // 检查步长和循环方向
                    MemoryFlow.appendStore(blocks,loop,ir.branches.discardSlots,trips); // 当无用尾部不可见时简化条件追加写
                forwardNeighbor(blocks,loop,predicate,step,bodyDefinitions); // 查找可由相邻迭代复用的读写结果
            } // 这个分支到这里结束
            BasicBlock fastHeader = new BasicBlock("p6u" + ir.nextOptimized++); // 新建判断能否再做一整组的基本块
            BasicBlock fastBody = new BasicBlock("p6u" + ir.nextOptimized++); // 新建一次执行多轮的基本块
            Map<String, String> fastNames = new LinkedHashMap<>(); // 建表记录批量路径中的新名字
            for (String name : initial.keySet()) { // 依次检查从循环外传入的初值中登记的名字
                String group=ir.fresh(); // 分配一个新的 %p6opt 名字，避免和原有结果冲突
                fastNames.put(name,group); // 登记替换关系，后面用 group 代替 name
                Span range=ir.privateLoads.get(name); // 查询 name 已经推算出的上下界
                if (range!=null && shortRemainder(body)) bounds.put(group,range.union(new Span(0,0))); // 这里处理 range 已经有值且 shortRemainder 的检查通过的情况
            } // 对 name 的处理结束，继续看下一项
            Map<String, String> state = new LinkedHashMap<>(fastNames); // 复制批量路径中的新名字，后面的修改只影响这份副本
            Map<String,String> strides = indexStrides(body,induction,initial.keySet(),bodyDefinitions); // 找出随归纳变量按步长移动的地址
            Map<String,LaneAddress> streams=laneAddresses(new Loop(preheader,header,body,initial,next,induction,limit), // 记录相邻访问的基址、偏移和边界信息
                    step,predicate,bodyDefinitions); // 结合步长和比较方向，判断一组迭代的地址能否共用基址
            Map<Stream,Map<Long,String>> lanes=new LinkedHashMap<>(); // 建表记录每一路的值
            Map<String,String> bases = new LinkedHashMap<>(); // 建表记录数组基址

            int factor = 4; // 把倍率设为 4
            if (!strides.isEmpty() && body.lines.size()<=16) { // 这里处理地址每轮移动的距离不为空且循环体的指令数不超过 16 的情况
                boolean costly = body.lines.stream().anyMatch(line -> line.contains(" = srem ") // 检查是否至少有一项符合条件
                        || line.contains(" = sdiv ") || line.contains(" = call ")); // 除法和函数调用也算开销大的操作，后面会少复制几份
                factor = costly ? 8 : 16; // 标记 costly 为真时取 8，否则取 16
            } // 这个分支到这里结束
            List<String> setup=new ArrayList<>(); // 准备存放进入循环前要做的准备
            String[] offsets=new String[factor]; // 准备数组 offsets，按位置保存相对起点的偏移
            String groupStep=null; // 先用 null 表示 groupStep 还没确定
            if (dynamic) { // 步长要运行时才知道，先在循环外算好每一份代码的偏移
                if (strides.isEmpty()) continue; // 如果地址每轮移动的距离为空，就跳过这一项
                offsets[1]=ir.emit(setup,"sext i32 "+stride+" to i64"); // 保留符号，把 stride 从 i32 转为 i64
                for (int k=2;k<factor;k++) // 循环变量 k 从 2 开始，k 小于 factor 时继续
                    offsets[k]=ir.emit(setup,"mul i64 "+offsets[1]+", "+k); // 把两项相乘，结果记作 offsets[k]
                groupStep=ir.emit(setup,"mul i32 "+stride+", "+factor); // 让 stride 乘以 factor
            } // 对 dynamic 成立时的处理到这里结束
            for (int iteration = 0; iteration < factor; iteration++) { // 这是编译器在复制循环体。每份都要接着上一份的结果算，不能都用初值
                if (progress!=null) bounds.put(state.get(induction),progress); // 若 progress 已经有值，就记下 state[induction]的取值范围，供后续判断使用
                Map<String, String> names = new LinkedHashMap<>(state); // 复制本轮各状态的值，后面的修改只影响这份副本
                names.put(branch.group(1), "true"); // 这份代码只在确认能走完整组后执行，循环条件可以直接当作真
                for (String line : body.lines) { // 逐行检查循环体的指令
                    int equals = line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
                    if (equals >= 0) names.put(line.substring(0, equals), ir.fresh()); // 若这行定义了新值，就为这份副本中的结果分配新名字，避免和原定义冲突
                } // 对 line 的处理结束，继续看下一项
                for (int i = 0; i < body.lines.size() - 1; i++) { // 按下标逐行扫描当前块，注意末尾跳转和普通计算的分界
                    String line = body.lines.get(i); // 取出循环体的指令中下标为 i 的那一行
                    int end = line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
                    String dest = end<0 ? "" : line.substring(0,end); // 按“end 小于 0”的判断结果选择目标的取值
                    if (iteration!=0 && (!dynamic || iteration==factor-1) && dest.equals(next.get(induction))) { // 后几轮可从组首直接算下标，步长未知时只改最后一次更新
                        String change=dynamic?groupStep:Integer.toString((iteration+1)*step); // 按“需要在运行时才能确定”的判断结果选择 change 的取值
                        fastBody.lines.add(names.get(dest)+" = add i32 "+fastNames.get(induction)+", "+change); // 把两项加起来
                        continue; // 跳过本轮剩下的代码，继续下一轮
                    } // 这个分支到这里结束
                    LaneAddress access=streams.get(dest); // 查找按步长变化的访问，用 dest 定位
                    if (access!=null && !access.bounded) { // 检查边界是否足够明确
                        long offset=access.delta+(long)iteration*step, last=(long)(factor-1)*step; // 算当前访问离组首多远，再算本组最后一轮离组首多远
                        if (offset<Math.min(last,0) || offset>Math.max(last,0)) access=null; // 检查下标偏移是否在允许范围内，符合条件时把 access 改为空值
                    } // 这个分支到这里结束
                    if (access!=null) { // 这里处理 access 已经有值的情况
                        long offset=access.delta+(long)iteration*step; // 根据前面的值计算偏移量
                        Map<Long,String> group=lanes.computeIfAbsent(access.stream,k->new LinkedHashMap<>()); // 查已有记录，还没有才创建并缓存，避免重复生成
                        if (group.containsKey(offset)) { // 这里处理 group 中有 offset 的情况
                            names.put(dest,group.get(offset)); // 登记替换关系，后面用 group[offset] 代替 dest
                            continue; // 跳过本轮剩下的代码，继续下一轮
                        } // 这个分支到这里结束
                        if (!group.isEmpty()) { // 这里处理 group 不为空的情况
                            Map.Entry<Long,String> origin=group.entrySet().iterator().next(); // 取得回边传入的新值
                            fastBody.lines.add(names.get(dest)+" = getelementptr "+access.stream.type+", ptr " // 按元素类型和下标算地址，暂时不读写内存
                                    +origin.getValue()+", i64 "+(offset-origin.getKey())); // 从已有地址再移动两个偏移量的差，省掉重新计算基址
                            group.put(offset,names.get(dest)); // 在 group 中记录 offset 对应 dest 替换后的名字
                            continue; // 跳过本轮剩下的代码，继续下一轮
                        } // 这个分支到这里结束
                        group.put(offset,names.get(dest)); // 在 group 中记录 offset 对应 dest 替换后的名字
                    } else if (strides.containsKey(dest)) { // 这里处理 strides 中有 dest 的情况
                        if (iteration==0) bases.put(dest,names.get(dest)); // 若 iteration 为零，就记下数组基址，按 dest 查找
                        else { // 从第二份开始，沿用第一份算好的地址
                            fastBody.lines.add(names.get(dest)+" = getelementptr "+strides.get(dest)+", ptr " // 按元素类型和下标算地址，暂时不读写内存
                                    +bases.get(dest)+", i64 "+(dynamic?offsets[iteration]:Long.toString((long)iteration*step))); // 步长未知就用预先生成的偏移，否则直接填入常量
                            continue; // 跳过本轮剩下的代码，继续下一轮
                        } // 这个分支到这里结束
                    } // 这个分支到这里结束
                    if (ir.privateLoads.containsKey(dest)) bounds.put(names.get(dest),ir.privateLoads.get(dest)); // 若原读取有已知范围，就把它传给复制后的新名字
                    fastBody.lines.add(renameValues(line, names)); // 复制这条指令，同时换成当前路径的新名字
                } // 本轮处理完，更新 i 再检查循环条件
                state = new LinkedHashMap<>(); // 建表记录本轮各状态的值
                for (String name : initial.keySet()) state.put(name, renameValues(next.get(name), names)); // 依次检查从循环外传入的初值中登记的名字
            } // 本轮处理完，更新 iteration 再检查循环条件
            fastBody.lines.add("br label %" + fastHeader.name); // 让当前块直接跳到 fastHeader
            for (String name : initial.keySet()) fastHeader.lines.add(fastNames.get(name) + " = phi i32 [ " // 依次检查从循环外传入的初值中登记的名字，把初次进入和回跳时的值合到一起
                    + initial.get(name) + ", %" + preheader.name + " ], [ " + state.get(name) + ", %" + fastBody.name + " ]"); // 第一次取入口初值，下一组取本组最后一次更新的值
            String wideIndex = ir.emit(fastHeader.lines, "sext i32 " + fastNames.get(induction) + " to i64"); // 保留符号扩宽整数，给中间计算留出空间
            String distance=Long.toString((long)(factor-1)*step), direction=null; // 算组首到组尾的距离，先不加运行时的方向判断
            if (dynamic) { // 步长不固定时，除了看组尾下标，还要检查移动方向是否正确
                distance=offsets[factor-1]; // 步长要运行时才知道，就用预先算好的最后一个偏移
                direction=ir.emit(setup,"icmp "+(increasing?"sgt":"slt")+" i32 "+stride+", 0"); // 按原来的比较方式生成新的判断结果
                preheader.lines.addAll(preheader.lines.size()-1,setup); // 把这段指令接到 preheader 块
            } // 对 dynamic 成立时的处理到这里结束
            String finalIndex = ir.emit(fastHeader.lines, "add i64 " + wideIndex + ", " + distance); // 让 wideIndex 加上 distance
            String wideLimit = ir.emit(fastHeader.lines, "sext i32 " + limit + " to i64"); // 保留符号，把 limit 从 i32 转为 i64
            String guard = ir.emit(fastHeader.lines, "icmp " + predicate + " i64 " + finalIndex + ", " + wideLimit); // 按原来的比较方式生成新的判断结果
            if (dynamic) guard=ir.emit(fastHeader.lines,"and i1 "+direction+", "+guard); // 若需要在运行时才能确定，就所有条件都成立才通过
            fastHeader.lines.add("br i1 " + guard + ", label %" + fastBody.name + ", label %" + header.name); // 条件为真就去 fastBody，否则去 header
            preheader.lines.set(preheader.lines.size() - 1, "br label %" + fastHeader.name); // 让当前块直接跳到 fastHeader
            ir.math.lowerInvariantDivision(preheader,fastHeader,fastBody); // 将不变除数的准备步骤移出循环体
            for (int i = 0; i < header.lines.size(); i++) { // 整组做不完时，原循环要从快路径留下的位置继续，不能又从头开始
                String line = header.lines.get(i); // 取出头部的指令中下标为 i 的那一行
                if (!line.contains(" = phi i32 ")) continue; // 如果 line 中没有 “= phi i32”，就跳过这一项
                String name = line.substring(0, line.indexOf(" = ")); // 取等号左侧定义的结果名
                header.lines.set(i, name + " = phi i32 [ " + fastNames.get(name) + ", %" + fastHeader.name // 为每条来边列出对应的值，运行时只取其中一个
                        + " ], [ " + next.get(name) + ", %" + body.name + " ]"); // 剩余循环每跑完一轮，仍从原循环体接收更新值
            } // 本轮处理完，更新 i 再检查循环条件
            Map<String, BasicBlock> ordered = new LinkedHashMap<>(); // 建表记录调整后的基本块顺序
            for (BasicBlock block : blocks.values()) { // 按原顺序遍历，准备把整组执行的块接入控制流图
                if (block == header) { // 这里处理 block 等于 header 的情况
                    ordered.put(fastHeader.name, fastHeader); // 按新的先后顺序放入 fastHeader
                    ordered.put(fastBody.name, fastBody); // 按新的先后顺序放入 fastBody
                } // 这个分支到这里结束
                ordered.put(block.name, block); // 按新的先后顺序放入 block
            } // 对 block 的处理结束，继续看下一项
            blocks.clear(); // 先清空旧的块表，马上按新顺序放回
            blocks.putAll(ordered); // 用新顺序重建块表
            if (step == 1 && predicate.equals("slt")) { // 正向每次加一的循环还有机会跨过完整周期，或把连续更新合成一次
                Loop l=new Loop(preheader,header,body,initial,next,induction,limit); // 把入口、头、体和跨轮状态装在一起，方便后面分析
                if (new PhaseBatch(ir,l).emit(blocks,fastHeader)) { // 这里处理 emit 的检查通过的情况
                    rebuildPredecessors(blocks); // 按当前的跳转目标重新登记每个基本块的前驱
                    continue; // 跳过本轮剩下的代码，继续下一轮
                } // 这个分支到这里结束
                if (!new CycleReduction(ir).run(blocks,l,fastHeader) // run 的检查未通过且 deferRemainder 的检查未通过时，合成多步模递推，处理界限和运行时条件
                        && !ir.recurrences.deferRemainder(blocks,l,fastHeader,fastBody,factor,fastNames,false,false)) // 另外还要判断 deferRemainder 的检查未通过
                    ir.recurrences.combineModularSteps(blocks,l,fastHeader,fastNames,bounds); // 合成多步模递推，处理界限和运行时条件
                Map<String,Span> retry=ir.ranges.specializeRanges(l,fastHeader,fastBody,fastNames,bounds,null); // 为满足区间条件的循环构造专门路径
                new OrbitReduction(ir).run(blocks,l,fastHeader); // 组织重复状态探测、整轮推进和余下计算
                PeriodicMap.tryFold(ir,blocks,l); // 对单状态取余循环尝试周期合并
                ir.ranges.retryRanges(blocks,l,fastHeader,fastNames,retry,factor); // 先执行一段前缀，再检查能否转入批量路径
            } else if (step==-1 && decreasing) { // 这里处理 step 等于 -1 且循环下标逐次减小的情况
                Loop l=new Loop(preheader,header,body,initial,next,induction,limit); // 把入口、头、体和跨轮状态装在一起，方便后面分析
                if (!ir.recurrences.deferRemainder(blocks,l,fastHeader,fastBody,factor,fastNames,true,predicate.equals("sge")) // 递减循环也先试着延后取余，并告诉它下界是否包含在内
                        && predicate.equals("sgt")) ir.recurrences.reverseModulo(blocks,l,fastHeader); // 为下标递减的模递推构造批处理
            } // 这个分支到这里结束
            if (!dynamic && !(step==1 && predicate.equals("slt"))) { // 检查步长和循环方向
                Integer b=constant(limit); // 检查 limit 能否直接读成整数常量
                Span iv=Span.FULL; // 还不能确定更窄的范围，先按整个整数范围处理
                if (b!=null) { // 这里处理 b 已经有值的情况
                    long lo=increasing?Integer.MIN_VALUE:(long)b+(predicate.equals("sgt")?1:0); // 按“循环下标逐次增大”的判断结果选择下界的取值
                    long hi=decreasing?Integer.MAX_VALUE:(long)b-(predicate.equals("slt")?1:0); // 按“循环下标逐次减小”的判断结果选择上界的取值
                    if (lo<=hi) iv=new Span(lo,hi); // 若 lo 不超过 hi，就用 lo 和 hi 确定范围两端
                } // 这个分支到这里结束
                Loop l=new Loop(preheader,header,body,initial,next,induction,limit); // 把入口、头、体和跨轮状态装在一起，方便后面分析
                ir.ranges.specializeRanges(l,fastHeader,fastBody,fastNames,bounds,iv); // 为满足区间条件的循环构造专门路径
            } // 这个分支到这里结束
            rebuildPredecessors(blocks); // 按当前的跳转目标重新登记每个基本块的前驱
        } // 本轮处理完，更新 cursor 再检查循环条件
    } // transformLoops 处理完毕

} // LoopOptimizer 的定义到这里结束

final class SmallLoops { // 对成本可控的小循环生成直线指令
    private final Optimizer ir; // 保存共享的优化器，生成临时名和调用其他优化时用它
    private int budget=260; // 把剩余预算设为 260
    SmallLoops(Optimizer ir) { this.ir=ir; } // 取得临时值分配器及其他循环分析结果

    private record Pair(String value,String position) {} // 将候选值与原始位置保存在一起

    private Pair choose(List<String> code,List<Pair> items,int lo,int hi,String predicate) { // 分治比较候选，同时保留获胜位置
        if (hi-lo==1) return items.get(lo); // 如果 hi-lo 等于 1，就返回 items[lo]
        int mid=(lo+hi)/2; // 用 lo+hi 除以 2 取商
        Pair a=choose(code,items,lo,mid,predicate), b=choose(code,items,mid,hi,predicate); // 左右两半各选出一个候选，再比较这两个结果
        String test=ir.emit(code,"icmp "+predicate+" i32 "+b.value+", "+a.value); // 按原来的比较方式生成新的判断结果
        String select="select i1 "+test+", i32 "; // 拼出 select 的判断条件和候选值
        return new Pair(ir.emit(code,select+b.value+", i32 "+a.value), // 把各项信息合成 Pair 返回
                        ir.emit(code,select+b.position+", i32 "+a.position)); // 下标用同一个条件选，保证它和选中的值来自同一项
    } // choose 处理完毕

    boolean emit(Map<String,BasicBlock> blocks,Loop l,int step,boolean inclusive,String exit, // 核算次数和成本，展开并修正循环出口
                 Map<String,Span> loads,Map<String,Span> bounds) { // loads 给出原读取范围，bounds 用来记录展开后新名字的范围
        Integer start=constant(l.start()),limit=constant(l.limit()); // 分别尝试把这几个操作数解析成常量，不能确定时保留 null
        if (start==null || limit==null || step==0 || l.initial().containsValue("undef") // 检查循环边界和步进条件
                || l.next().containsValue("undef") || !terminator(l.body()).equals("br label %"+l.head().name)) return false; // 未满足 emit 的要求，交回调用者处理
        long distance=(step>0?(long)limit-start:(long)start-limit)+(inclusive?1:0); // 根据前面的值计算间距
        long stride=Math.abs((long)step); // 取绝对值，确定步长
        if (distance<=0 || distance>16*stride) return false; // 如果 distance 不超过 0 或 distance 大于 16*stride，就放弃这次改写
        int n=(int)((distance+stride-1)/stride); // 用 distance+stride-1 除以 stride 取商
        long last=start+(long)n*step; // 用 start 加上 (long)n*step
        if (last<Integer.MIN_VALUE || last>Integer.MAX_VALUE) return false; // 如果 last 小于整数下限或 last 大于整数上限，就放弃这次改写
        int cost=l.instructions().size()*n; // 用循环体内的指令数乘以 n
        if (cost>Math.min(144,budget)) return false; // 展开超过 144 条或超过剩余预算就保留循环
        Winner w=n>=2?ir.vectors.indexedExtremum(l,step<0):null; // 找出同时维护极值与位置的循环，条件不符就留空
        if (w!=null && n<4 && (Math.abs(step)!=1 || !ir.vectors.firstWins(l,w))) w=null; // 检查步长和循环方向，符合条件时把 w 改为空值
        if (w==null && n>12) return false; // 如果 w 还没确定且 n 大于 12，就放弃这次改写
        int divisions=0; // 把 divisions 设为 0
        for (String line:l.instructions()) // 按原顺序检查循环体里的每条计算指令
            if (line.contains(" = phi ") || line.contains(" = alloca ") || line.contains("undef") // 检查是否涉及额外的内存分配
                    || line.contains("poison") || line.endsWith(":")) return false; // 未满足 emit 的要求，交回调用者处理
            else if (line.contains(" = srem ") || line.contains(" = sdiv ")) divisions++; // 如果 line 中有 “= srem”或 line 中有 “= sdiv”，就把 divisions 加一
        if (divisions>=2 && n>=2) return false; // 如果 divisions 至少为 2 且 n 至少为 2，就放弃这次改写
        if (divisions==1 && n>=4 && ir.recurrences.shortReduction(blocks,l,n,step,exit,loads,bounds)) { // 这里处理 divisions 等于 1 且 n 至少为 4 且 shortReduction 的检查通过的情况
            budget-=cost; // 从剩余的额度中扣除本次用量
            return true; // 告诉调用者这次尝试成功了
        } // 上面的情况会直接返回，其余情况继续往下判断
        Map<String,String> state=new LinkedHashMap<>(l.initial()); // 复制循环初值，后面的修改只影响这份副本
        List<String> code=new ArrayList<>(); // 准备存放将要生成的指令
        List<Pair> items=new ArrayList<>(); // 准备存放收集到的条目
        boolean displaced=w!=null && ir.vectors.firstWins(l,w); // 判断 w 已经有值且 firstWins 的检查通过
        if (w!=null && !displaced) items.add(new Pair(state.get(w.value()),state.get(w.position()))); // 若 w 已经有值且标记 displaced 为假，就收集收集到的条目，留给后面统一处理
        for (int i=0;i<n;i++) { // 循环变量 i 从 0 开始，i 小于 n 时继续
            Map<String,String> names=new HashMap<>(state); // 复制本轮各状态的值，后面的修改只影响这份副本
            names.put(l.condition(),"true"); // 登记替换关系，后面用真代替 l 的循环条件
            for (String line:l.instructions()) { // 按原顺序检查循环体里的每条计算指令
                int eq=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
                if (eq<0) code.add(renameValues(line,names)); // 若这行没有定义新值，就复制这条指令，同时换成当前路径的新名字
                else { // 有返回值的指令需要给每一份结果起新名字
                    String rhs=renameValues(line.substring(eq+3),names); // 按新旧名字对照表改写这一行的寄存器引用
                    String old=line.substring(0,eq),fresh=ir.emit(code,rhs); // 记住旧名，用替换过的右式生成一条新指令并拿到新名
                    names.put(old,fresh); // 登记替换关系，后面用 fresh 代替 old
                    if (loads.containsKey(old)) bounds.put(fresh,loads.get(old)); // 若 loads 中有 old，就记下 fresh 的取值范围，供后续判断使用
                } // 这个分支到这里结束
            } // 对 line 的处理结束，继续看下一项
            if (w!=null) items.add(new Pair(names.getOrDefault(w.candidate(),w.candidate()),state.get(l.index()))); // 若 w 已经有值，就收集收集到的条目，留给后面统一处理
            l.next().forEach((k,v)->state.put(k,names.getOrDefault(v,v))); // 依次处理 l.next() 中的每个条目
            state.put(l.index(),Long.toString(start+(long)(i+1)*step)); // 把这次算出的值记到 state，后面用同一名字就能取到
        } // 本轮处理完，更新 i 再检查循环条件
        if (w!=null) { // 这里处理 w 已经有值的情况
            String pred=w.last()?w.predicate().substring(0,2)+"e":w.predicate(); // 按“last 返回真”的判断结果选择前驱块的取值
            Pair best=choose(code,items,0,items.size(),pred); // 分治比较候选，同时保留获胜位置
            state.put(w.value(),best.value()); // 把 w 的值对应的值更新为 best 的值
            state.put(w.position(),best.position()); // 把 w 的位置对应的值更新为 best 的位置
            ir.vectors.forwardWinner(l,w,blocks.get(exit),displaced); // 用已知的获胜值替换出口处的重复读取
        } // 这个分支到这里结束
        state.forEach((k,v)->code.add(k+" = add i32 "+v+", 0")); // 依次处理 state 中的每个条目
        code.add(l.head().lines.get(l.head().lines.size()-2)); // 收集将要生成的指令，留给后面统一处理
        code.add("br label %"+exit); // 无条件跳到 exit 块
        budget-=cost; // 从剩余的额度中扣除本次用量
        blocks.remove(l.body().name); // 从块表移除已被替代的 l.body() 的标签
        l.head().lines=code; // 把整理后的指令写回循环头块
        return true; // 告诉调用者这次尝试成功了
    } // emit 处理完毕
} // SmallLoops 的定义到这里结束

final class CyclicAccess { // 处理下标取余造成的周期性绕回
    private final Optimizer ir; // 保存共享的优化器，生成临时名和调用其他优化时用它
    private static final Pattern INDEX=Pattern.compile("getelementptr \\[\\d+ x i32\\], ptr \\S+, i32 0, i32 (\\S+)"); // 定义正则，后面用来识别下标
    private record Phase(String offset,int divisor) {} // 记录下标偏移及取模的周期

    CyclicAccess(Optimizer ir) { this.ir=ir; } // 接入循环变换所需的共享上下文

    boolean split(Map<String,BasicBlock> blocks,Loop l) { // 将可连续访问的区间与绕回位置分开处理
        if (!l.start().equals("0") || l.initial().size()>3 || l.instructions().size()>34) return false; // 如果循环初值与 0 不同或循环初值的数量大于 3 或循环体内的指令数大于 34，就放弃这次改写
        Integer end=constant(l.limit()); // 检查循环的终止边界是不是已知整数
        if (end!=null && end<32) return false; // 如果 end 已经有值且 end 小于 32，就放弃这次改写
        Set<String> local=new HashSet<>(l.initial().keySet()); // 拷贝当前内容，准备单独处理 local
        local.add(l.condition()); // 把 l 的循环条件加入 local
        Map<String,String> additions=new LinkedHashMap<>(); // 建表记录要补入的内容
        Map<String,Phase> residues=new LinkedHashMap<>(); // 建表记录各项余数
        Set<Phase> streams=new LinkedHashSet<>(); // 用集合记录按步长变化的访问
        additions.put(l.index(),"0"); // 记下要补入的内容，按循环下标查找
        boolean write=false; // 把 write 标为假
        for (String s:l.instructions()) { // 按原顺序检查循环体里的每条计算指令
            if (s.startsWith("store ")) { write=true; continue; } // 这条指令是写入时，把 write 标为真，跳到下一轮
            int eq=s.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            if (eq<0 || s.contains(" = call ")) return false; // 如果这行没有定义新值或 s 中有 “= call”，就放弃这次改写
            String name=s.substring(0,eq),rhs=s.substring(eq+3); // 拆出赋值左边的名字和右边的运算
            local.add(name); // 把 name 加入 local
            Matcher bin=BINARY.matcher(rhs), index=INDEX.matcher(rhs); // 分别匹配整数二元运算和下标
            if (bin.matches()) { // 匹配到整数二元运算，接着检查它的操作数
                String a=bin.group(2),b=bin.group(3); // 从匹配结果中分别取出左操作数、右操作数
                if (bin.group(1).equals("add")) { // 这里处理操作是 add 的情况
                    if (b.equals(l.index())) { String tmp=a; a=b; b=tmp; } // b 与循环下标相同时交换两项的位置，方便按同一顺序匹配
                    if (a.equals(l.index()) && !local.contains(b) && (b.startsWith("%") || constant(b)!=null)) // 检查表达式与循环下标的关系
                        additions.put(name,b); // 记下要补入的内容，按 name 查找
                } else if (bin.group(1).equals("srem") && additions.containsKey(a)) { // 这里处理操作是 srem 且 additions 中有 a 的情况
                    Integer d=constant(b); // 检查 b 能否直接读成整数常量
                    if (d!=null && d>=32) residues.put(name,new Phase(additions.get(a),d)); // 若 d 已经有值且 d 至少为 32，就记下各项余数，按 name 查找
                } // 这个分支到这里结束
            } else if (index.matches() && residues.containsKey(index.group(1))) // 匹配到下标且 residues 中有 index 匹配出的第 1 项时，收集按步长变化的访问，留给后面统一处理
                streams.add(residues.get(index.group(1))); // 收集按步长变化的访问，留给后面统一处理
        } // 对 s 的处理结束，继续看下一项
        if (streams.isEmpty() || streams.size()>2 || // 检查下标偏移是否在允许范围内
                (!write && streams.stream().noneMatch(p->p.offset.startsWith("%")))) return false; // 未满足 split 的要求，交回调用者处理
        List<String> guard=new ArrayList<>(); // 准备存放保护条件
        String ok=ir.emit(guard,"icmp sge i32 "+l.limit()+", 32"); // 判断左边是否大于等于右边
        for (Phase p:streams) if (!p.offset.equals("0")) { // 从按步长变化的访问中逐个取出 p
            Integer k=constant(p.offset); // 检查 p.offset 能否直接读成整数常量
            if (k!=null && k<0) return false; // 如果 k 已经有值且 k 小于 0，就放弃这次改写
            String room=ir.emit(guard,"sub i32 -2147483648, "+l.limit()); // 用左边的值减去右边的值，结果记作 room
            String fits=ir.emit(guard,"icmp ule i32 "+p.offset+", "+room); // 按无符号数判断左边是否小于等于右边
            ok=ir.emit(guard,"and i1 "+ok+", "+fits); // 所有条件都成立才通过
        } // 这个分支到这里结束
        String id=ir.fresh().substring(6); // 从 ir.fresh() 截出编号
        BasicBlock start=new BasicBlock("p6run"+id), head=new BasicBlock("p6span"+id), // 为不同的执行路径分别创建基本块
                body=new BasicBlock("p6linear"+id), done=new BasicBlock("p6wrap"+id); // body 处理下标连续的一段，done 在回绕时接到下一段
        Map<String,String> names=new LinkedHashMap<>(), init=new LinkedHashMap<>(), next=new LinkedHashMap<>(); // 分别记录原名和新值的对应关系、初始值、下一轮使用的值
        names.put(l.condition(),"true"); // 登记替换关系，后面用真代替 l 的循环条件
        for (String key:l.initial().keySet()) { // 逐个检查循环头里需要从上一轮传过来的值
            String entry=ir.fresh(), inner=ir.fresh(); // 给每段的入口值和段内每一轮的值各取一个新名字
            names.put(key,inner); // 登记替换关系，后面用 inner 代替 key
            init.put(inner,entry); // 把 inner 对应的值更新为 entry
            start.lines.add(entry+" = phi i32 [ "+l.initial().get(key)+", %"+l.before().name+" ], [ "+inner+", %"+done.name+" ]"); // 把初次进入和回跳时的值合到一起
        } // 对 key 的处理结束，继续看下一项
        String iv=names.get(l.index()), base=init.get(iv); // 取段内的下标和本段起点，后面据此求还能走多远
        String len=ir.emit(start.lines,"sub i32 "+l.limit()+", "+base); // 计算循环边界减 base，结果记作 len
        Map<Phase,String> displacement=new LinkedHashMap<>(); // 建表记录地址偏移
        for (Phase p:streams) { // 从按步长变化的访问中逐个取出 p
            String first=ir.emit(start.lines,"add i32 "+base+", "+p.offset); // 计算 base 加 p.offset，结果记作 first
            String phase=ir.emit(start.lines,"srem i32 "+first+", "+p.divisor); // 求有符号余数，结果记作 phase
            String left=ir.emit(start.lines,"sub i32 "+p.divisor+", "+phase); // 计算 p.divisor 减 phase，结果记作 left
            String shorter=ir.emit(start.lines,"icmp slt i32 "+left+", "+len); // 判断 left 是否小于 len
            len=ir.emit(start.lines,"select i1 "+shorter+", i32 "+left+", i32 "+len); // shorter 为真时取 left，否则取 len
            displacement.put(p,ir.emit(start.lines,"sub i32 "+phase+", "+base)); // 记下地址偏移，按 p 查找
        } // 对 p 的处理结束，继续看下一项
        String stop=ir.emit(start.lines,"add i32 "+base+", "+len); // 让 base 加上 len
        start.lines.add("br label %"+head.name); // 让当前块直接跳到 head
        for (String s:l.instructions()) { // 按原顺序检查循环体里的每条计算指令
            int at=s.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            if (at>=0) { // 这里处理这行定义了新值的情况
                String name=s.substring(0,at); // 取等号左侧定义的结果名
                names.put(name,ir.fresh()); // 为这份副本中的结果分配新名字，避免和原定义冲突
                String shift=displacement.get(residues.get(name)); // 查找地址偏移
                if (shift!=null) { // 这里处理 shift 已经有值的情况
                    body.lines.add(names.get(name)+" = add i32 "+iv+", "+shift); // 计算 iv 加 shift
                    continue; // 跳过本轮剩下的代码，继续下一轮
                } // 这个分支到这里结束
            } // 这个分支到这里结束
            body.lines.add(renameValues(s,names)); // 复制这条指令，同时换成当前路径的新名字
        } // 对 s 的处理结束，继续看下一项
        body.lines.add("br label %"+head.name); // 让当前块直接跳到 head
        for (String key:l.initial().keySet()) { // 逐个检查循环头里需要从上一轮传过来的值
            String inner=names.get(key), value=renameValues(l.next().get(key),names); // 找到段内变量，再把下一轮要用的值换成段内的新名字
            next.put(inner,value); // 把 inner 对应的值更新为 value
            head.lines.add(inner+" = phi i32 [ "+init.get(inner)+", %"+start.name+" ], [ "+value+", %"+body.name+" ]"); // 为每条来边列出对应的值，运行时只取其中一个
        } // 对 key 的处理结束，继续看下一项
        String test=ir.emit(head.lines,"icmp slt i32 "+iv+", "+stop); // 判断 iv 是否小于 stop
        head.lines.add("br i1 "+test+", label %"+body.name+", label %"+done.name); // 条件为真就去 body，否则去 done
        String again=ir.emit(done.lines,"icmp slt i32 "+iv+", "+l.limit()); // 判断左边是否小于右边
        done.lines.add("br i1 "+again+", label %"+start.name+", label %"+l.head().name); // 条件为真就去 start，否则去循环头
        Loop inner=new Loop(start,head,body,init,next,iv,stop); // 把入口、头、体和跨轮状态装在一起，方便后面分析
        if (!ir.vectors.vectorize(blocks,inner,false,false)) return false; // 如果 vectorize 的检查未通过，就放弃这次改写
        guard.add("br i1 "+ok+", label %"+start.name+", label %"+l.head().name); // 条件为真就去 start，否则去循环头
        l.before().lines.remove(l.before().lines.size()-1); // 移除 l.before() 的旧终结指令，为新跳转留位置
        l.before().lines.addAll(guard); // 把保护条件接到 l.before() 块
        int pos=0; // 把位置设为 0
        for (String key:l.initial().keySet()) { // 逐个检查循环头里需要从上一轮传过来的值
            l.head().lines.set(pos,l.head().lines.get(pos)+", [ "+names.get(key)+", %"+done.name+" ]"); // 把改写后的内容放回循环头的指令的对应位置
            pos++; // 把位置加一
        } // 对 key 的处理结束，继续看下一项
        for (BasicBlock b:List.of(start,head,body,done)) blocks.put(b.name,b); // 逐个处理这几个新块，按名字登记到块表，把 b 按标签加入块表
        return true; // 告诉调用者这次尝试成功了
    } // split 处理完毕
} // CyclicAccess 的定义到这里结束

final class RepeatCells { // 合并外层重复执行的同一批单元更新
    private final Optimizer ir; // 保存共享的优化器，生成临时名和调用其他优化时用它
    private static final Pattern STORE=Pattern.compile("store i32 ([^,]+), ptr (%\\w+)"); // 定义正则，后面用来识别写入指令
    private static final Pattern LOAD=Pattern.compile("load i32, ptr (%\\w+)"); // 定义正则，后面用来识别读取指令
    RepeatCells(Optimizer ir) { this.ir=ir; } // 绑定生成器以写入新表达式
    private String op(List<String> dst,String rhs) { return ir.emit(dst,rhs); } // 生成一条有结果的算术指令

    private String factor(List<String> dst,String visits,int a) { // 计算重复更新对应的累计系数
        if (a==1) return visits; // 如果 a 等于 1，就返回 visits
        if (a==-1) return op(dst,"and i32 "+visits+", 1"); // 如果 a 等于 -1，就提前返回
        String sum="0"; // 把累计和设为 0
        int power=a,unit=1; // 从系数 a 的一次幂开始，同时记录对应的累加系数
        for (int bit=0;bit<31;bit++) { // 从 0 开始，用 bit 依次处理 31 项
            if (power==1 && unit==0) break; // 如果 power 等于 1 且 unit 为零，就停止这次查找
            String candidate=power==1?sum:op(dst,"mul i32 "+sum+", "+power); // 根据条件决定是否让 sum 乘以 power
            if (unit!=0) candidate=op(dst,"add i32 "+candidate+", "+unit); // 若 unit 不为零，就让 candidate 加上 unit
            String mask=op(dst,"and i32 "+visits+", "+(1<<bit)); // 按位与留下两边共同为 1 的位，结果记作 mask
            String some=op(dst,"icmp ne i32 "+mask+", 0"); // 判断 mask 是否不等于 0
            sum=op(dst,"select i1 "+some+", i32 "+candidate+", i32 "+sum); // some 为真时取 candidate，否则取 sum
            unit*=power+1; // 把当前因子乘进 unit
            power*=power; // 把当前因子乘进 power
        } // 本轮处理完，更新 bit 再检查循环条件
        return sum; // 返回累计和
    } // factor 处理完毕

    private static boolean uses(String line,String name) { // 检查表达式是否引用受限的值
        Matcher m=REGISTER.matcher(line); // 准备找出这段文字里所有以 % 开头的名字
        while (m.find()) if (m.group().equals(name)) return true; // 在这条指令里继续查找寄存器名
        return false; // 返回假，表示这个条件不成立
    } // uses 处理完毕

    boolean apply(Map<String,BasicBlock> blocks,Loop loop,BasicBlock tail,int step,boolean inclusive) { // 验证读写形状，合并可等价重复的单元更新
        BasicBlock entry=loop.before(),inner=loop.head(),body=loop.body(); // 区分内层循环的入口、判断块和实际更新数组的块
        if (entry.predecessors.size()!=1 || entry.lines.size()!=1 || tail.predecessors.size()!=1 // 检查块的前驱和跳转关系
                || tail.lines.size()!=2 || inner.lines.size()!=3 || body.lines.size()>40) return false; // 未满足 apply 的要求，交回调用者处理
        BasicBlock top=entry.predecessors.get(0); // 取出第一个前驱，检查从哪里进入当前块
        if (top.lines.size()!=3 || top.predecessors.size()!=2 || !top.predecessors.contains(tail) // 检查块的前驱和跳转关系
                || !terminator(tail).equals("br label %"+top.name)) return false; // 未满足 apply 的要求，交回调用者处理
        Matcher branch=COND.matcher(terminator(top)); // 尝试提取分支条件以及真、假两个去向
        if (!branch.matches() || !branch.group(2).equals(entry.name)) return false; // 如果没有匹配到条件跳转或真分支标签与入口块的标签不同，就放弃这次改写
        BasicBlock out=blocks.get(branch.group(3)); // 找到条件不成立时会进入的块
        if (new HashSet<>(List.of(entry,inner,body,tail,top,out)).size()!=6) return false; // 检查数量和结构限制，满足条件时放弃这次改写
        BasicBlock pre=top.predecessors.get(0)==tail?top.predecessors.get(1):top.predecessors.get(0); // 排除外层循环的回边，剩下的前驱就是第一次进入的位置
        String phi=top.lines.get(0); // 取出第一条指令，检查块头的合流值
        int split=phi.indexOf(" = phi i32 "); // 查找“= phi i32”首次出现的位置
        if (split<1 || !"0".equals(edgeValue(phi,pre.name))) return false; // 出现“split 小于 1”等情况之一就放弃这次改写
        String cursor=phi.substring(0,split); // 从 phi 截出当前下标
        String inc=edgeValue(phi,tail.name); // 从 phi 中找出来自收尾部分的标签的值
        String test=branch.group(1)+" = icmp slt i32 "+cursor+", "; // 把结果名和右侧计算拼成一条新的 IR 指令
        if (!top.lines.get(1).startsWith(test) || // 外层判断必须是计数器小于循环次数
                !tail.lines.get(0).equals(inc+" = add i32 "+cursor+", 1")) return false; // 未满足 apply 的要求，交回调用者处理
        String visits=top.lines.get(1).substring(test.length()); // 从当前文本截出后面要分析的部分
        if (visits.equals(cursor) || visits.equals("undef") || visits.equals("poison")) return false; // 出现“visits 与 cursor 相同”等情况之一就放弃这次改写
        Integer count=constant(visits),start=constant(loop.start()),limit=constant(loop.limit()); // 分别尝试把这几个操作数解析成常量，不能确定时保留 null
        if (count!=null && count<2 || start==null || limit==null || (step!=1 && step!=-1)) return false; // 检查循环边界和步进条件，有一项不合要求就放弃这次改写
        long end=(long)limit+(inclusive?step:0); // 用 limit 加上 inclusive?step:0
        if (end>Integer.MAX_VALUE || end<Integer.MIN_VALUE || (end-start)*step<4) return false; // 检查结果是否会超出整数范围，有一项不合要求就放弃这次改写
        Map<String,String> roots=new HashMap<>(),points=new HashMap<>(); // 分别记录地址所属的原始对象、points
        String dest=null,value=null; // 预留两个位置，分别记录写到哪里和写入什么
        int position=-1; // 先用 -1 表示还没找到相应位置
        List<String> lines=loop.instructions(); // 取出循环体中除终结指令外的指令
        for (int i=0;i<lines.size();i++) { // 用 i 逐项遍历指令
            String line=lines.get(i); // 取出指令中下标为 i 的那一行
            if (line.contains("undef") || line.contains("poison") || uses(line,cursor)) return false; // 用到未定义值、poison 或外层计数器时，不能把各轮当成相同更新
            int cut=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            if (cut<0) { // 这里处理这行没有定义新值的情况
                Matcher m=STORE.matcher(line); // 尝试匹配写入指令
                if (dest!=null || !m.matches()) return false; // 如果 dest 已经有值或没有匹配到写入指令，就放弃这次改写
                value=m.group(1); // 从匹配结果中取出写入值
                dest=m.group(2); // 从匹配结果中取出目标地址
                position=i; // 把 i 作为位置
            } else { // 有赋值结果的指令里，继续找数组地址的来源
                Matcher g=ARRAY_GEP.matcher(line.substring(cut+3)); // 尝试匹配数组元素寻址
                if (!g.matches()) continue; // 如果没有匹配到数组元素寻址，就跳过这一项
                String name=line.substring(0,cut); // 取等号左侧定义的结果名
                if (!blocks.get("entry").lines.contains(g.group(2)+" = alloca "+g.group(1))) return false; // 检查是否涉及额外的内存分配，满足条件时放弃这次改写
                roots.put(name,g.group(2)); // 记下地址所属的原始对象，按 name 查找
                points.put(name,g.group(3)); // 在 points 中记录 name 对应元素下标
            } // 这个分支到这里结束
        } // 本轮处理完，更新 i 再检查循环条件
        if (dest==null || !loop.index().equals(points.get(dest))) return false; // 如果 dest 还没确定或循环下标与 points[dest] 不同，就放弃这次改写
        String old=null; // 暂时还没有找到原值
        Map<String,Integer> coeff=new HashMap<>(); // 建表记录各结果的系数
        for (int i=0;i<lines.size();i++) { // 用 i 逐项遍历指令
            if (i==position) continue; // 如果 i 等于 position，就跳过这一项
            String line=lines.get(i); // 取出指令中下标为 i 的那一行
            int cut=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            String name=line.substring(0,cut),rhs=line.substring(cut+3); // 分出这条指令定义的名字和它的计算式
            Matcher load=LOAD.matcher(rhs),bin=BINARY.matcher(rhs); // 分别匹配读取指令和整数二元运算
            if (load.matches()) { // 匹配到读取指令时进入这个分支
                String p=load.group(1); // 从匹配结果中取出结果名
                if (!roots.containsKey(p) || i>position) return false; // 如果 roots 中没有 p 或 i 大于 position，就放弃这次改写
                if (roots.get(p).equals(roots.get(dest))) { // 这里处理 roots[p] 与 roots[dest] 相同的情况
                    if (old!=null || !loop.index().equals(points.get(p))) return false; // 如果 old 已经有值或循环下标与 points[p] 不同，就放弃这次改写
                    old=name; // 把 name 作为原值
                    coeff.put(name,1); // 记下各结果的系数，按 name 查找
                } // 这个分支到这里结束
            } else if (roots.containsKey(name)) { // 这里处理 roots 中有 name 的情况
                if (coeff.containsKey(points.get(name))) return false; // 如果 coeff 中有 points[name]，就放弃这次改写
            } else if (bin.matches()) { // 匹配到整数二元运算时进入这个分支
                String l=bin.group(2),r=bin.group(3); // 从匹配结果中分别取出左操作数、右操作数
                int x=coeff.getOrDefault(l,0),y=coeff.getOrDefault(r,0); // 看左右两项各含多少份原数组元素，不依赖旧值就记 0
                if (x==0 && y==0) continue; // 如果 x 为零且 y 为零，就跳过这一项
                int a; // 用 a 保存本条运算后旧值的系数
                switch (bin.group(1)) { // 按运算符推算旧值在结果里占多少份
                    case "add" -> a=x+y; // 两个表达式相加，旧值的系数也相加
                    case "sub" -> a=x-y; // 两个表达式相减，旧值的系数也相减
                    case "mul" -> { // 乘法要确认另一项是常数，才能直接放大系数
                        Integer k=constant(x==0?l:r); // 检查 x==0?l:r 能否直接读成整数常量
                        if (k==null) return false; // k 还没确定时，放弃这次改写
                        a=k*(x+y); // 用 k 乘以 x+y
                    } // 结束按不同情况选择处理方式
                    case "shl" -> { // 左移 k 位等于乘以 2 的 k 次方
                        Integer k=constant(r); // 检查 r 能否直接读成整数常量
                        if (k==null || k<0 || k>=32) return false; // 如果 k 还没确定或 k 小于 0 或 k 至少为 32，就放弃这次改写
                        a=x<<k; // 把 x 左移 k 位
                    } // 结束按不同情况选择处理方式
                    default -> { return false; } // 其他运算无法按这套规则推算系数，放弃合并
                } // 结束按不同情况选择处理方式
                if (a!=0) coeff.put(name,a); // 若 a 不为零，就记下各结果的系数，按 name 查找
            } else return false; // 未满足 apply 的要求，交回调用者处理
        } // 本轮处理完，更新 i 再检查循环条件
        int a=coeff.getOrDefault(value,0); // 优先查各结果的系数，查不到就用 0
        if (a!=0) { // 这里处理 a 不为零的情况
            if (old==null) return false; // old 还没确定时，放弃这次改写
            List<String> setup=new ArrayList<>(); // 准备存放进入循环前要做的准备
            String scale=factor(setup,visits,a); // 计算重复更新对应的累计系数
            entry.lines.addAll(0,setup); // 把 0 接到 entry 块
            List<String> work=new ArrayList<>(); // 准备存放还要检查的项
            String change=op(work,"sub i32 "+value+", "+old); // 用 value 减去 old
            String total=op(work,"mul i32 "+change+", "+scale); // 让 change 乘以 scale
            String result=op(work,"add i32 "+old+", "+total); // 让 old 加上 total
            body.lines.set(position,"store i32 "+result+", ptr "+dest); // 把这次更新的结果写回目标地址
            body.lines.addAll(position,work); // 把位置接到 body 块
        } // 这个分支到这里结束
        tail.lines.set(0,inc+" = add i32 "+visits+", 0"); // 加零让值保持不变，同时保留原来的结果名
        return true; // 告诉调用者这次尝试成功了
    } // apply 处理完毕
} // RepeatCells 的定义到这里结束

final class SparseResult { // 仅计算循环结束后实际会被读取的少量位置
    private static final Pattern STORE=Pattern.compile("store i32 ([^,]+), ptr (%\\w+)"); // 定义正则，后面用来识别写入指令
    private static final Pattern LOAD=Pattern.compile("load i32, ptr (%\\w+)"); // 定义正则，后面用来识别读取指令
    private final Optimizer ir; // 保存共享的优化器，生成临时名和调用其他优化时用它
    SparseResult(Optimizer ir) { this.ir=ir; } // 连接优化上下文

    private static boolean ordinary(String rhs) { // 限制可复制到循环出口的表达式种类
        if (ARRAY_GEP.matcher(rhs).matches() || LOAD.matcher(rhs).matches() || // 检查数组元素寻址、读取指令、整数 select 的格式和操作数
                CHOICE.matcher(rhs).matches() || COMPARE.matcher(rhs).matches() || // 选择和比较只计算值，也允许在需要结果的地方重算
                rhs.startsWith("zext i1 ") || rhs.startsWith("sext i1 ")) return true; // 返回真，表示这个条件成立
        Matcher m=BINARY.matcher(rhs); // 按整数二元运算的格式匹配，提取运算符和左右两项
        if (!m.matches()) return false; // 如果没有匹配到整数二元运算，就返回假
        Integer b=constant(m.group(3)); // 检查右操作数能否直接读成整数常量
        return switch (m.group(1)) { // 按运算类型分别计算并返回结果
            case "sdiv","srem" -> b!=null && b!=0 && b!=-1; // 除数要是确定的常量，并避开除零和最小整数除以 -1
            case "shl" -> b!=null && b>=0 && b<32; // i32 左移的位数必须确定，且只能是 0 到 31
            default -> true; // 通过前面检查的其他二元运算可以重算
        }; // 结束按不同情况选择处理方式
    } // ordinary 处理完毕

    boolean apply(Map<String,BasicBlock> blocks,Loop loop,BasicBlock exit,int step,boolean inclusive, // 找出有需求的下标，重建对应计算并绕开原循环
                  Set<String> local) { // 用 local 检查循环内定义的值有没有被外部代码直接使用
        BasicBlock head=loop.head(),body=loop.body(); // 分别取出判断是否继续的循环头和写数组的循环体
        if (exit==head || exit==body || exit==loop.before() || exit.predecessors.size()!=1 || // 检查块的前驱和跳转关系
                head.lines.size()!=3 || body.lines.size()>36 || head.lines.get(0).contains("undef")) return false; // 未满足 apply 的要求，交回调用者处理
        Integer init=constant(loop.start()),limit=constant(loop.limit()); // 分别尝试把这几个操作数解析成常量，不能确定时保留 null
        if (init==null || limit==null || (step!=1 && step!=-1)) return false; // 起止点要能确定，且只处理每轮前进或后退一格的循环
        long end=(long)limit+(inclusive?step:0),trips=(end-init)*step; // 把边界统一成第一个不执行的下标，正走倒走都能算出次数
        if (trips<8 || end>Integer.MAX_VALUE || end<Integer.MIN_VALUE) return false; // 如果 trips 小于 8 或 end 大于整数上限或 end 小于整数下限，就放弃这次改写
        int low=Math.min(init,(int)end-step); // 取较小值，确定低位
        String target=null; // 暂时还没有找到目标
        Map<String,String> defs=new HashMap<>(); // 建表记录每个名字对应的定义
        for (String line:loop.instructions()) { // 按原顺序检查循环体里的每条计算指令
            if (line.contains("undef") || line.contains("poison")) return false; // 如果 line 中有 “undef”或 line 中有 “poison”，就放弃这次改写
            int cut=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            if (cut>0) { // 这里处理 cut 大于 0 的情况
                String rhs=line.substring(cut+3); // 跳过等号和空格，只保留右侧的计算内容
                if (!ordinary(rhs)) return false; // 如果 ordinary 的检查未通过，就放弃这次改写
                defs.put(line.substring(0,cut),rhs); // 按结果名记住生成它的指令，方便稍后反查
            } else { // 没有结果名的指令只允许是要追踪的那次写入
                Matcher put=STORE.matcher(line); // 尝试匹配写入指令
                if (target!=null || !put.matches()) return false; // 如果 target 已经有值或没有匹配到写入指令，就放弃这次改写
                target=put.group(2); // 从匹配结果中取出目标地址
            } // 这个分支到这里结束
        } // 对 line 的处理结束，继续看下一项
        Matcher addr=ARRAY_GEP.matcher(defs.getOrDefault(target,"")); // 尝试匹配数组元素寻址
        if (!addr.matches() || !addr.group(3).equals(loop.index())) return false; // 如果没有匹配到数组元素寻址或元素下标与循环下标不同，就放弃这次改写
        String type=addr.group(1),base=addr.group(2); // 取出数组类型和基地址，核对读写的是不是同一个数组
        Integer length=constant(type.substring(1,type.indexOf(' '))); // 检查这个操作数能否直接读成整数常量
        String decl=base+" = alloca "+type; // 把结果名和右侧计算拼成一条新的 IR 指令
        if (length==null || low<0 || low+trips>length || // 检查是否包含需要检查的内容
                !blocks.get("entry").lines.contains(decl)) return false; // 未满足 apply 的要求，交回调用者处理

        Map<String,String> addresses=new HashMap<>(); // 建表记录地址及其来源
        for (BasicBlock b:blocks.values()) for (String line:b.lines) { // 逐块逐行检查函数里的指令
            if (line.equals(decl) || !line.contains(base)) continue; // 如果 line 与 decl 相同或 line 中没有 base，就跳过这一项
            Matcher token=REGISTER.matcher(line); // 准备找出这段文字里所有以 % 开头的名字
            while (token.find()) if (token.group().equals(base)) { // 在这条指令里继续查找寄存器名
                int cut=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
                if (cut<1) return false; // 如果 cut 小于 1，就放弃这次改写
                Matcher g=ARRAY_GEP.matcher(line.substring(cut+3)); // 尝试匹配数组元素寻址
                if (!g.matches() || !g.group(1).equals(type) || !g.group(2).equals(base) // 检查数组元素寻址的格式和操作数
                        || g.group(3).equals("undef") || g.group(3).equals("poison")) return false; // 未满足 apply 的要求，交回调用者处理
                addresses.put(line.substring(0,cut),g.group(3)); // 记下地址及其来源
            } // 这个分支到这里结束
        } // 对 line 的处理结束，继续看下一项
        Map<String,String> demands=new HashMap<>(); // 建表记录后面实际会用到的位置
        for (BasicBlock b:blocks.values()) { // 扫描所有块，确认循环结果到底被哪几条指令读取
            boolean effect=false; // 把 effect 标为假
            for (String line:b.lines) { // 逐行检查 b 的指令
                int cut=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
                String rhs=cut<0?line:line.substring(cut+3); // 按“这行没有定义新值”的判断结果选择等号右侧的表达式的取值
                Matcher use=REGISTER.matcher(rhs); // 准备找出这段文字里所有以 % 开头的名字
                while (use.find()) { // 在这条指令里继续查找寄存器名
                    String v=use.group(); // 从匹配结果中取出当前寄存器名
                    if (b!=body && b!=head && local.contains(v)) return false; // 如果 b 不等于 body 且 b 不等于 head 且 local 中有 v，就放弃这次改写
                    if (!addresses.containsKey(v)) continue; // 如果 addresses 中没有 v，就跳过这一项
                    if (STORE.matcher(line).matches() && line.endsWith(", ptr "+v)) continue; // 检查写入指令的格式和操作数，满足条件时跳到下一轮
                    if (b!=exit || effect || cut<1 || !LOAD.matcher(rhs).matches()) return false; // 只允许出口中尚未跨过副作用的读取使用这个地址
                    demands.put(line,addresses.get(v)); // 记下后面实际会用到的位置，按 line 查找
                } // 重新检查循环条件，决定是否继续
                if (b==exit && (cut<0 || !ordinary(rhs))) effect=true; // 出口遇到不能安全跨过的操作后，就不能把计算移到它后面
            } // 对 line 的处理结束，继续看下一项
        } // 对 b 的处理结束，继续看下一项
        if (demands.isEmpty() || demands.size()>4 || 4*demands.size()>trips) return false; // 检查数量和结构限制，有一项不合要求就放弃这次改写

        List<String> result=new ArrayList<>(); // 按原顺序收集结果，稍后统一返回或写回
        for (String line:exit.lines) { // 逐行检查出口块的指令
            String index=demands.get(line); // 查找后面实际会用到的位置，用 line 定位
            if (index!=null) { // 这里处理 index 已经有值的情况
                String delta=ir.emit(result,"sub i32 "+index+", "+low); // 用 index 减去 low
                String in=ir.emit(result,"icmp ult i32 "+delta+", "+trips); // 按无符号数判断 delta 是否小于 trips
                String safe=ir.emit(result,"select i1 "+in+", i32 "+index+", i32 "+low); // in 为真时取 index，否则取 low
                Map<String,String> names=new HashMap<>(); // 建表记录原名和新值的对应关系
                names.put(loop.index(),safe); // 登记替换关系，后面用 safe 代替循环下标
                names.put(loop.condition(),"true"); // 登记替换关系，后面用真代替 loop 的循环条件
                for (String op:loop.instructions()) { // 按原顺序检查循环体里的每条计算指令
                    int cut=op.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
                    if (cut<0) result.add(renameValues(op,names)); // 若这行没有定义新值，就复制这条指令，同时换成当前路径的新名字
                    else { // 对有结果的指令，按这个下标重算并给结果换名
                        String value=ir.emit(result,renameValues(op.substring(cut+3),names)); // 换成这份副本的名字，再生成对应的指令
                        names.put(op.substring(0,cut),value); // 记住原名字对应的新值，改写后续引用时直接查表
                    } // 这个分支到这里结束
                } // 对 op 的处理结束，继续看下一项
            } // 这个分支到这里结束
            result.add(line); // 把这条指令原样加入新列表
        } // 对 line 的处理结束，继续看下一项
        exit.lines.clear(); // 清空出口块的指令，避免沿用上次的记录
        exit.lines.addAll(result); // 把结果接到 exit 块
        String condition=loop.condition(); // 取得循环头用于条件跳转的比较结果名
        head.lines.clear(); // 清空循环头的指令，避免沿用上次的记录
        head.lines.add(loop.index()+" = add i32 0, "+end); // 把两项加起来
        head.lines.add(condition+" = icmp ne i32 0, 0"); // 检查两边是否不同
        head.lines.add("br label %"+exit.name); // 让当前块直接跳到 exit
        blocks.remove(body.name); // 从块表移除已被替代的循环体的标签
        return true; // 告诉调用者这次尝试成功了
    } // apply 处理完毕
} // SparseResult 的定义到这里结束
