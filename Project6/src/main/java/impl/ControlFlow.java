package impl; // 和其他优化类放在同一个包，方便共享类和方法

import java.util.*; // 引入存指令、查名字和去重用的集合
import java.util.regex.*; // 用正则从 IR 文本中提取操作数和标签
import static impl.IR.*; // 直接使用 IR 里的类型、指令匹配规则和图操作


final class ControlFlow { // 沿着变量和跳转找出重复工作，改图后同步更新前驱和 phi
    private final Optimizer ir; // 保存共享的优化器，生成临时名和调用其他优化时用它
    ControlFlow(Optimizer ir) { this.ir = ir; } // 保存优化器，改写指令时可分配新名字并使用其他分析结果

    void groupLoadedSums(Collection<BasicBlock> blocks) { // 把连续加减的读取值两两相加，缩短每一步都等前一步算完的依赖链
        Map<String,Integer> uses=new LinkedHashMap<>(); // 建表记录每个结果被使用的次数
        for (BasicBlock b:blocks) for (String line:b.lines) { // 逐块逐行检查函数里的指令
            int at=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            Matcher tokens=REGISTER.matcher(at<0?line:line.substring(at+3)); // 统计等号右面的使用次数，不能把左边的定义也算一次使用
            while (tokens.find()) uses.merge(tokens.group(),1,Integer::sum); // 每找到一次引用，就给这个名字的使用次数加一
        } // 对 line 的处理结束，继续看下一项
        record Sum(String op,String start,String term) {} // 表示求和链中的运算符、起点和当前项
        for (BasicBlock b:blocks) { // 逐块寻找能重新分组的求和链
            Map<String,Sum> sums=new LinkedHashMap<>(); // 建表记录累加项
            Set<String> reads=new HashSet<>(); // 记下本块里哪些值是直接从内存读出来的
            for (String line:b.lines) { // 逐行检查 b 的指令
                Matcher load=READ32.matcher(line); // 尝试匹配整数读取
                if (load.matches()) reads.add(load.group(1)); // 若匹配到整数读取，就把读出的结果名加入 reads
                int at=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
                if (at<0) continue; // 没有等号就没有新的定义，继续看下一条
                Matcher m=BINARY.matcher(line.substring(at+3)); // 按整数二元运算的格式匹配，提取运算符和左右两项
                if (m.matches() && (m.group(1).equals("add") || m.group(1).equals("sub")) // 在二元运算里挑出连续相加或相减的候选项
                        && reads.contains(m.group(3))) // 还要求右边这一项正好是本块里读出来的数
                    sums.put(line.substring(0,at),new Sum(m.group(1),m.group(2),m.group(3))); // 按结果名记下运算符、之前的累积值和这次加减的数
            } // 对 line 的处理结束，继续看下一项
            if (sums.size()<3) continue; // 如果累加项的数量小于 3，就跳过这一项
            Set<String> skipped=new HashSet<>(); // 记住哪些中间计算已并入新表达式，写回时要跳过旧指令
            Map<String,List<String>> replace=new LinkedHashMap<>(); // 用最后一个结果名查应该换上的整段新指令
            for (int i=b.lines.size()-1;i>=0;i--) { // 用 i 从后往前检查，先看后面的结果再找前面的来源
                String line=b.lines.get(i); // 取出 b 的指令中下标为 i 的那一行
                int at=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
                if (at<0) continue; // 没有等号就没有新的定义，继续看下一条
                String name=line.substring(0,at); // 取等号左侧定义的结果名
                Sum root=sums.get(name); // 查这条定义能不能作为一串加减运算的末尾
                if (root==null || skipped.contains(name)) continue; // 如果 root 还没确定或 skipped 中有 name，就跳过这一项
                List<String> terms=new ArrayList<>(), interior=new ArrayList<>(); // terms 收集每次加减的数，interior 收集可删的中间结果名
                terms.add(root.term); // 先收下最后一项，接着往前找
                String acc=root.start; // 从最后一次加减所用的旧值开始往前追
                while (uses.getOrDefault(acc,0)==1 && sums.containsKey(acc)) { // 中间结果只有一个使用者才可以并进来，否则删掉会影响别处
                    Sum next=sums.get(acc); // 找到上一条产生累积值的计算
                    if (!next.op.equals(root.op)) break; // 运算符必须相同，遇到加减混用就停止合并
                    interior.add(acc); // 记下这条可被替代的中间计算
                    terms.add(next.term); // 把上一轮从内存读出的那一项也加入求和列表
                    acc=next.start; // 再往前追它所依赖的上一个累积值
                } // 重新检查循环条件，决定是否继续
                if (terms.size()<3) continue; // 少于三项时不值得重新分组
                skipped.addAll(interior); // 标记这些中间结果，避免后面再把它们当作新的起点
                List<String> code=new ArrayList<>(); // 准备存放将要生成的指令
                while (terms.size()>1) { // 每一层把相邻两项合起来，直到只剩它们的总和
                    List<String> layer=new ArrayList<>(); // 准备存放当前层的结果
                    for (int j=0;j<terms.size();j+=2) // 用 j 逐项遍历参与计算的各项，每次前进 2 项
                        layer.add(j+1==terms.size()?terms.get(j):ir.emit(code, // 奇数项时最后一个直接带到下一层，能配对的就生成加法
                                "add i32 "+terms.get(j)+", "+terms.get(j+1))); // 把相邻两项先加在一起，下一层就少算一个独立项
                    terms=layer; // 下一层只处理刚刚合并出来的部分和
                } // 重新检查循环条件，决定是否继续
                code.add(name+" = "+root.op+" i32 "+acc+", "+terms.get(0)); // 原来连续做减法时，最后用起始值一次减去所有项的和
                replace.put(name,code); // 记下可直接替换的值，按 name 查找
            } // 本轮处理完，更新 i 再检查循环条件
            if (replace.isEmpty()) continue; // 如果可直接替换的值为空，就跳过这一项
            List<String> out=new ArrayList<>(); // 准备存放新生成的指令
            for (String s:b.lines) { // 逐行检查 b 的指令
                int at=s.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
                String key=at<0?"":s.substring(0,at); // 有结果名就用它查表，没有结果名的指令用空串跳过匹配
                if (replace.containsKey(key)) out.addAll(replace.get(key)); // 找到替换方案就把整组新指令放到原来最后一条的位置
                else if (!skipped.contains(key)) out.add(s); // 没被合并的原指令保留，已经并进去的中间计算不再输出
            } // 对 s 的处理结束，继续看下一项
            b.lines=out; // 把整理后的指令写回 b 块
        } // 对 b 的处理结束，继续看下一项
    } // groupLoadedSums 处理完毕

    private String canonical(String name, Map<String, String> aliases) { // 沿替换表查到值的最终代表
        Set<String> visited = new HashSet<>(); // 用集合记录已经访问过的名字
        while (aliases.containsKey(name) && visited.add(name)) name = aliases.get(name); // 例如 %v3 指向 %v2，%v2 又指向 10，就一直查到 10。visited 防止绕圈
        return name; // 返回结果名
    } // canonical 处理完毕

    String replaceValues(String text, Map<String, String> aliases) { // 将指令引用替换为当前有效的值名
        Matcher matcher = REGISTER.matcher(text); // 准备找出这段文字里所有以 % 开头的名字
        StringBuilder output = new StringBuilder(); // 准备拼接要输出的文本
        while (matcher.find()) matcher.appendReplacement(output, Matcher.quoteReplacement(canonical(matcher.group(), aliases))); // 在这条指令里继续查找寄存器名
        matcher.appendTail(output); // 最后一次匹配后剩下的文字也要接回去
        return output.toString(); // 把计算结果转成文本返回
    } // replaceValues 处理完毕

    private String trivialPhi(String name, String rhs) { // 判断 phi 能否折叠为唯一的有效输入
        Matcher input = INCOMING.matcher(rhs); // 尝试匹配 phi 的值和来源块
        String common = null; // 先用 null 表示 common 还没确定
        while (input.find()) { // 在这条指令里继续查找 phi 的值和来源块
            String value = input.group(1); // 从匹配结果中取出输入值
            if (value.equals(name)) continue; // 自己指向自己的回边没有提供新值，继续看其他输入
            if (common != null && !common.equals(value)) return null; // 两条来边给的值不同，还得保留 phi，让程序按实际路径选
            common = value; // 把 value 作为当前的 common
        } // 重新检查循环条件，决定是否继续
        return common == null ? "undef" : common; // common 还没确定时取 “undef”，否则取 common
    } // trivialPhi 处理完毕

    private String fold(String rhs, Map<String, String> booleans) { // 折叠常量运算并化简冗余的布尔转换
        Matcher extend = EXTEND.matcher(rhs); // 尝试匹配布尔值到整数的零扩展
        if (extend.matches()) { // 匹配到布尔值到整数的零扩展，接着检查它的操作数
            if (extend.group(1).equals("true")) return "1"; // 如果扩展前的布尔值与真相同，就返回 1
            if (extend.group(1).equals("false")) return "0"; // 如果扩展前的布尔值与假相同，就返回 0
        } // 这一类指令的匹配处理完成
        Matcher compare = COMPARE.matcher(rhs); // 尝试提取比较方式和左右两个操作数
        if (compare.matches()) { // 匹配到整数比较，接着检查它的操作数
            String op = compare.group(1), a = compare.group(2), b = compare.group(3); // 从匹配结果中分别取出比较方式、左操作数、右操作数
            Integer x = constant(a), y = constant(b); // 分别尝试把这几个操作数解析成常量，不能确定时保留 null
            if (x != null && y != null) { // 这里处理 x 已经有值且 y 已经有值的情况
                boolean result = switch (op) { // 根据 op 选择结果的计算方式
                    case "eq" -> x.intValue() == y.intValue(); // 两个整数相等时比较成立，比较的是数值
                    case "ne" -> x.intValue() != y.intValue(); // 判断整数值是否不相等
                    case "slt" -> x < y; // 有符号小于比较
                    case "sle" -> x <= y; // 有符号小于等于比较
                    case "sgt" -> x > y; // 有符号大于比较
                    default -> x >= y; // 剩下支持的比较是大于等于
                }; // 结束按不同情况选择处理方式
                return Boolean.toString(result); // 把计算结果转成文本返回
            } // 上面的情况会直接返回，其余情况继续往下判断
            if (op.equals("ne") && b.equals("0") && booleans.containsKey(a)) return booleans.get(a); // 布尔值先扩成 0 或 1，再判断是否非零，结果就是最初那个布尔值
        } // 这一类指令的匹配处理完成
        Matcher binary = BINARY.matcher(rhs); // 按整数二元运算的格式匹配，提取运算符和左右两项
        if (!binary.matches()) return rhs; // 如果没有匹配到整数二元运算，就保留原表达式
        String op = binary.group(1), a = binary.group(2), b = binary.group(3); // 从匹配结果中分别取出运算符、左操作数、右操作数
        Integer x = constant(a), y = constant(b); // 分别尝试把这几个操作数解析成常量，不能确定时保留 null
        if (x != null && y != null) { // 这里处理 x 已经有值且 y 已经有值的情况
            if ((op.equals("sdiv") || op.equals("srem")) && (y == 0 || (x == Integer.MIN_VALUE && y == -1))) return rhs; // 不能让编译器在折叠常量时自己做一次除零。特殊边界也交回原指令
            if (op.equals("shl") && (y < 0 || y >= 32)) return rhs; // 如果操作是 shl 且 y 小于 0 或 y 至少为 32，就保留原表达式
            int result = switch (op) { // 根据 op 选择结果的计算方式
                case "add" -> x + y; // 两个常量相加，直接得到和
                case "sub" -> x - y; // 两个常量相减，直接得到差
                case "mul" -> x * y; // 提前算出两个常量的乘积
                case "sdiv" -> x / y; // 整数除法向零截断，例如 -7 除以 2 得 -3
                case "srem" -> x % y; // 提前求余数，符号跟被除数一致
                default -> x << y; // 剩下匹配到的运算是左移
            }; // 结束按不同情况选择处理方式
            return Integer.toString(result); // 把计算结果转成文本返回
        } // 上面的情况会直接返回，其余情况继续往下判断
        if (op.equals("add")) { // 这里处理操作是 add 的情况
            if (a.equals("0")) return b; // 如果 a 与 0 相同，就返回 b
            if (b.equals("0")) return a; // 如果 b 与 0 相同，就返回 a
        } // 这个分支到这里结束
        if (op.equals("sub") && b.equals("0")) return a; // 如果操作是 sub 且 b 与 0 相同，就返回 a
        if (op.equals("sdiv") && b.equals("1")) return a; // 如果操作是 sdiv 且 b 与 1 相同，就返回 a
        if (op.equals("mul")) { // 这里处理操作是 mul 的情况
            if (a.equals("0") || b.equals("0")) return "0"; // 如果 a 与 0 相同或 b 与 0 相同，就返回 0
            if (a.equals("1")) return b; // 如果 a 与 1 相同，就返回 b
            if (b.equals("1")) return a; // 如果 b 与 1 相同，就返回 a
            if (x != null) { String swap = a; a = b; b = swap; y = x; } // 把常量统一换到右边，这样 8*x 和 x*8 就能共享下面的判断
            if (y != null && y > 0 && (y & (y - 1)) == 0) // 正数只有一个二进制位为 1，才是 2 的幂。例如乘 8 可以左移 3 位
                return "shl i32 " + a + ", " + Integer.numberOfTrailingZeros(y); // 例如 8 的二进制末尾有三个零，所以乘 8 可以改成左移 3 位
        } // 这个分支到这里结束
        return rhs; // 返回原来的表达式
    } // fold 处理完毕

    void simplify(Collection<BasicBlock> blocks, Map<String, String> aliases) { // 传播替换关系并反复化简直到稳定
        boolean changed; // 记录这次扫描是否改变了任何一条指令
        do { // 先执行一遍，后面根据本轮有没有变化决定是否重来
            changed = false; // 开始新一轮，先清掉上次的改动标记
            Map<String, String> booleans = new LinkedHashMap<>(); // 第一遍先记住哪个整数来自布尔值，后面遇到和 0 的比较可以直接查
            for (BasicBlock block : blocks) for (String line : block.lines) { // 逐块逐行检查函数里的指令
                int equals = line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
                if (equals < 0) continue; // 没有等号就没有新的定义，继续看下一条
                Matcher extend = EXTEND.matcher(replaceValues(line.substring(equals + 3), aliases)); // 尝试匹配布尔值到整数的零扩展
                if (extend.matches()) booleans.put(line.substring(0, equals), extend.group(1)); // 若匹配到布尔值到整数的零扩展，就记下整数扩展前的布尔值
            } // 对 line 的处理结束，继续看下一项
            for (BasicBlock block : blocks) { // 第二遍逐块改写，块内可以复用表达式和读取结果
                Map<String, String> expressions = new LinkedHashMap<>(); // 换一个块就重新建表，因为另一条路径上的表达式不一定执行过
                Map<String, String> memory = new LinkedHashMap<>(); // 建表记录仍然可以复用的内存值
                List<String> kept = new ArrayList<>(); // 准备存放仍需保留的指令
                for (String line : block.lines) { // 逐行检查当前块的指令
                    int equals = line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
                    if (equals < 0) { // 这里处理这行没有定义新值的情况
                        String rewritten = replaceValues(line, aliases); // 沿 aliases 查到最终值，替换指令中的旧名字
                        if (rewritten.startsWith("store ")) { // 这里处理这条指令是写入的情况
                            memory.clear(); // 两个不同名字的指针也可能指向同一地址。先忘掉旧记录，再记这次写入
                            Matcher store = Pattern.compile("store (.+) ([^ ,]+), ptr (.+)").matcher(rewritten); // 按指令格式识别写入的值和地址
                            if (store.matches()) memory.put(store.group(1) + ", ptr " + store.group(3), store.group(2)); // 若匹配到模式 store，就记下仍然可以复用的内存值
                        } // 这个分支到这里结束
                        kept.add(rewritten); // 将改写后的指令加入保留列表
                        continue; // 跳过本轮剩下的代码，继续下一轮
                    } // 这个分支到这里结束
                    String name = line.substring(0, equals); // 取等号左侧定义的结果名
                    String rhs = replaceValues(line.substring(equals + 3), aliases); // 只替换等号右边用到的值，等号左边是本行新定义的名字
                    String replacement = rhs.startsWith("phi ") ? trivialPhi(name, rhs) : null; // 判断 phi 能否折叠为唯一的有效输入，条件不符就留空
                    if (rhs.startsWith("call ") && !ir.scalarCalls.accepts(rhs)) { // 这里处理这条指令是调用且不能复用该标量函数的调用结果的情况
                        if (ir.scalarCalls.readOnly(rhs)) replacement=memory.putIfAbsent(rhs,name); // 若调用只读内存，就首次出现就登记，已存在则取出之前保存的结果
                        else memory.clear(); // 可能有写入使旧值失效，清空记下的读写结果
                    } // 这个分支到这里结束
                    if (rhs.startsWith("load ")) replacement = memory.putIfAbsent(rhs.substring(5), name); // 第一次读就记住结果，再读同一位置时可直接拿上次的值
                    if (replacement == null) { // 这里处理 replacement 还没确定的情况
                        rhs = fold(rhs, booleans); // 折叠常量运算并化简冗余的布尔转换
                        if (!rhs.contains(" ")) replacement = rhs; // 如果只剩 15 或 %v1 这样的单个值，就不必再发一条计算指令
                        else if (reusable(rhs) || ir.scalarCalls.accepts(rhs)) replacement = expressions.putIfAbsent(rhs, name); // 若这条计算可以直接复用或可以复用该标量函数的调用结果，就首次出现就登记，已存在则取出之前保存的结果
                    } // 这个分支到这里结束
                    if (replacement != null && !replacement.equals(name)) aliases.put(name, replacement); // 能替换就记到 aliases，不能替换才把指令留下
                    else kept.add(name + " = " + rhs); // 把结果名和改写后的表达式拼成一条指令
                } // 对 line 的处理结束，继续看下一项
                if (!kept.equals(block.lines)) changed = true; // 只要一个块的指令发生变化，就值得再扫一遍，看看还能不能继续化简
                block.lines = kept; // 把整理后的指令写回 block 块
            } // 对 block 的处理结束，继续看下一项
        } while (changed); // 本轮有改动就再从头检查，直到没有变化
    } // simplify 处理完毕

    void threadStops(Map<String,BasicBlock> blocks) { // 在可判定的路径上直接转向停止分支
        int budget=128; // 把剩余预算设为 128
        for (BasicBlock head:new ArrayList<>(blocks.values())) { // 在块表副本上逐块检查，允许中途增删原图里的块
            if (head.lines.size()<3 || head.lines.size()>12) continue; // 如果循环头的指令数少于 3 或循环头有超过 12 条指令，就跳过这一项
            Matcher test=COND.matcher(terminator(head)); // 尝试提取分支条件以及真、假两个去向
            String phi=head.lines.get(0); // 取出第一条指令，检查块头的合流值
            if (!phi.contains(" = phi i32 ") || !test.matches()) continue; // 如果 phi 中没有 “= phi i32”或没有匹配到条件跳转，就跳过这一项
            String state=phi.substring(0,phi.indexOf(" = ")); // 取等号左侧定义的结果名
            for (BasicBlock before:head.predecessors) { // 依次查看每个前驱，弄清从哪条边到达这里
                if (before==head || before.predecessors.size()!=1 || before.lines.size()<3 // 检查块的前驱和跳转关系
                        || !terminator(before).equals("br label %"+head.name)) continue; // 跳过本轮剩下的代码，继续下一轮
                BasicBlock outer=before.predecessors.get(0); // 取出第一个前驱，检查从哪里进入当前块
                if (outer==head || outer==before) continue; // 如果 outer 等于 head 或 outer 等于 before，就跳过这一项
                String start=edgeValue(phi,before.name); // 从 phi 中找出来自前置块的标签的值
                String line=before.lines.get(before.lines.size()-2); // 取倒数第二行，也就是末尾跳转之前的指令
                if (start==null || !line.startsWith(start+" = select i1 ")) continue; // 检查所需信息是否齐全，有一项不合要求就跳到下一轮
                Matcher pick=CHOICE.matcher(line.substring(start.length()+3)); // 尝试匹配整数 select
                if (!pick.matches()) continue; // 如果没有匹配到整数 select，就跳过这一项
                boolean yes=constant(pick.group(2))!=null; // 判断解析出的整数已经有值
                String value=pick.group(yes?2:3),other=pick.group(yes?3:2); // 从匹配结果中分别取出 pick 匹配的内容、pick 匹配的内容
                if (constant(value)==null || constant(other)!=null) continue; // 如果 value 的整数值还没确定或 other 的整数值已经有值，就跳过这一项
                Map<String,String> values=new LinkedHashMap<>(); // 建表记录当前可用的值
                values.put(state,value); // 把 state 对应的值更新为 value
                for (int i=1;i<head.lines.size()-1;i++) { // 按下标逐行扫描当前块，注意末尾跳转和普通计算的分界
                    String expr=head.lines.get(i); // 取出循环头的指令中下标为 i 的那一行
                    int at=expr.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
                    if (at<1) { values.clear();break; } // at 小于 1 时，清空当前可用的值，避免沿用上次的记录，停止这次查找
                    String a=fold(renameValues(expr.substring(at+3),values),Map.of()); // 折叠常量运算并化简冗余的布尔转换
                    if (a.contains(" ") || a.startsWith("%")) { values.clear();break; } // a 中有 “”或 a 是局部名字时，清空当前可用的值，避免沿用上次的记录，停止这次查找
                    values.put(expr.substring(0,at),a); // 把这次算出的值记到 values，后面用同一名字就能取到
                } // 本轮处理完，更新 i 再检查循环条件
                String flag=values.get(test.group(1)); // 按名字查找当前这一步可以使用的值
                if (!"true".equals(flag) && !"false".equals(flag)) continue; // 如果真与 flag 不同且假与 flag 不同，就跳过这一项
                BasicBlock end=blocks.get(test.group(flag.equals("true")?2:3)); // 按跳转目标找终点
                if (end==outer || end==head || end==before || end.predecessors.size()!=1 // 检查块的前驱和跳转关系
                        || end.lines.size()>Math.min(36,budget) || !terminator(end).equals("br label %"+outer.name) // 出口太长或没有跳到预期位置时，不复制这条路径
                        || end.lines.stream().anyMatch(x->x.contains("phi ") || x.contains("alloca ") // 出口带有合流、分配等额外操作时也要排除
                                || x.contains("call ") || x.contains("undef") || x.contains("poison"))) continue; // 跳过本轮剩下的代码，继续下一轮
                if (outer.lines.stream().anyMatch(p->p.contains(" = phi ") && edgeValue(p,end.name)==null)) continue; // 检查合流时各个输入的来源，满足条件时跳到下一轮
                if (!dominators(blocks).get(head.name).contains(outer.name)) continue; // 如果存在绕过外层块就能到达循环头的路径，不做这次改写
                BasicBlock fast=new BasicBlock("p6stop"+ir.nextOptimized++); // 新建批量计算的基本块
                String cond=pick.group(1); // 从匹配结果中取出选择条件
                values.put(cond,Boolean.toString(yes)); // 把这次算出的值记到 values，后面用同一名字就能取到
                Map<String,String> addresses=new LinkedHashMap<>(); // 建表记录地址及其来源
                for (BasicBlock block:blocks.values()) for (String a:block.lines) { // 逐块逐行检查函数里的指令
                    int at=a.indexOf(" = getelementptr "); // 查找“= getelementptr”首次出现的位置
                    if (at>0 && ARRAY_GEP.matcher(a.substring(at+3)).matches()) // at 大于 0 且匹配到数组元素寻址时，记下地址及其来源
                        addresses.put(a.substring(0,at),a.substring(at+3)); // 记下地址及其来源
                } // 对 a 的处理结束，继续看下一项
                String address=null,stored=null; // 记录写到哪个地址，以及写进去的值
                for (int i=before.lines.size()-2;i>=0;i--) { // 用 i 从后往前检查，先看后面的结果再找前面的来源
                    String a=before.lines.get(i); // 取出前置块的指令中下标为 i 的那一行
                    if (a.contains("call ")) break; // 如果 a 中有 “call”，就停止这次查找
                    if (!a.startsWith("store ")) continue; // 如果这条指令不是写入，就跳过这一项
                    Matcher write=WRITE32.matcher(a); // 尝试匹配整数写入
                    if (write.matches()) { // 匹配到整数写入，接着检查它的操作数
                        address=addresses.getOrDefault(write.group(2),write.group(2)); // 优先查地址及其来源，查不到就用目标地址
                        stored=write.group(1); // 从匹配结果中取出写入值
                        for (int j=i-1;j>=0;j--) { // 用 j 从后往前检查，先看后面的结果再找前面的来源
                            String prev=before.lines.get(j); // 取出前置块的指令中下标为 j 的那一行
                            if (!prev.startsWith(stored+" = select i1 "+cond+",")) continue; // 只处理由同一个条件选出来的写入值
                            Matcher sel=CHOICE.matcher(prev.substring(stored.length()+3)); // 尝试匹配整数 select
                            if (sel.matches()) stored=sel.group(yes?2:3); // 若匹配到整数 select，就从匹配结果中取出 sel 匹配的内容
                            break; // 退出这层循环，不再检查后面的项
                        } // 本轮处理完，更新 j 再检查循环条件
                    } // 这一类指令的匹配处理完成
                    break; // 退出这层循环，不再检查后面的项
                } // 本轮处理完，更新 i 再检查循环条件
                for (int i=0;i<end.lines.size()-1;i++) { // 按下标逐行扫描当前块，注意末尾跳转和普通计算的分界
                    String expr=end.lines.get(i); // 取出终点的指令中下标为 i 的那一行
                    int at=expr.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
                    if (at<0) { // 这里处理这行没有定义新值的情况
                        String write=renameValues(expr,values); // 按新旧名字对照表改写当前用到的名字
                        Matcher put=WRITE32.matcher(write); // 尝试匹配整数写入
                        if (put.matches() && ir.branches.discardSlots.contains(put.group(2))) continue; // 写到专门接收无效写入的临时槽时，跳过它
                        address=null; // 暂时还没有找到地址
                        fast.lines.add(write); // 向 fast 块追加 write
                        continue; // 跳过本轮剩下的代码，继续下一轮
                    } // 这个分支到这里结束
                    String name=expr.substring(0,at); // 取等号左侧定义的结果名
                    String rhs=renameValues(expr.substring(at+3),values); // 按新旧名字对照表改写这一行的寄存器引用
                    Matcher select=Pattern.compile("select i1 (true|false), (?:i32|ptr) ([^,]+), (?:i32|ptr) (\\S+)").matcher(rhs); // 按指令格式识别条件选择的两项
                    String v=select.matches()?select.group(select.group(1).equals("true")?2:3):fold(rhs,Map.of()); // 按“匹配到模式 select”的判断结果选择 v 的取值
                    if (address!=null && v.startsWith("load i32, ptr ")) { // 这里处理 address 已经有值且 v 以“load i32, ptr”开头的情况
                        String from=v.substring("load i32, ptr ".length()); // 从 v 截出后面要分析的部分
                        if (address.equals(addresses.getOrDefault(from,from))) v=stored; // 地址相同就用刚才保存的写入值
                    } // 这个分支到这里结束
                    values.put(name,v.contains(" ")?ir.emit(fast.lines,v):v); // 把这次算出的值记到 values，后面用同一名字就能取到
                } // 本轮处理完，更新 i 再检查循环条件
                fast.lines.add(terminator(end)); // 向 fast 块追加终点的末行
                for (int k=0;k<outer.lines.size();k++) { // 用 k 逐项遍历外层循环的指令
                    String p=outer.lines.get(k); // 取出外层循环的指令中下标为 k 的那一行
                    if (!p.contains(" = phi ")) break; // 如果 p 中没有 “= phi”，就停止这次查找
                    String incoming=edgeValue(p,end.name); // 从 phi 中找出来自终点的标签的值
                    outer.lines.set(k,p+", [ "+renameValues(incoming,values)+", %"+fast.name+" ]"); // 修改原指令引用的名字，保持定义和使用一致
                } // 本轮处理完，更新 k 再检查循环条件
                head.lines.set(0,phi.replace("[ "+start+", %"+before.name+" ]","[ "+other+", %"+before.name+" ]")); // 把改写后的内容放回循环头的指令的对应位置
                before.lines.set(before.lines.size()-1,"br i1 "+cond+", label %"+(yes?fast:head).name+ // 按条件把控制流接到真、假两个目标
                        ", label %"+(yes?head:fast).name); // 按原条件方向接回循环头或直接结束的路径
                Map<String,BasicBlock> ordered=new LinkedHashMap<>(); // 建表记录调整后的基本块顺序
                for (BasicBlock b:blocks.values()) { // 重排块表，为直接停止的路径留出位置
                    ordered.put(b.name,b); // 按新的先后顺序放入 b
                    if (b==before) ordered.put(fast.name,fast); // 若 b 等于 before，就按新的先后顺序放入 fast
                } // 对 b 的处理结束，继续看下一项
                blocks.clear(); // 先清空旧的块表，马上按新顺序放回
                blocks.putAll(ordered); // 用新顺序重建块表
                budget-=end.lines.size(); // 从剩余的额度中扣除本次用量
                rebuildPredecessors(blocks); // 按当前的跳转目标重新登记每个基本块的前驱
                break; // 退出这层循环，不再检查后面的项
            } // 对 before 的处理结束，继续看下一项
        } // 对 head 的处理结束，继续看下一项
        if (budget<128) eliminateDead(blocks.values()); // 若 budget 小于 128，就从必须保留的操作追踪依赖并移除死指令
    } // threadStops 处理完毕

    void specializeEntry(Map<String,BasicBlock> blocks) { // 根据某条入口边上的已知值简化首次测试
        int budget=112; // 把剩余预算设为 112
        for (BasicBlock head:blocks.values()) { // 依次把每个基本块当成候选循环头
            if (head.predecessors.size()<2 || head.lines.size()<3 || !COND.matcher(terminator(head)).matches()) continue; // 如果循环头的前驱数少于 2 或循环头的指令数少于 3 或没有匹配到条件跳转，就跳过这一项
            String phi=head.lines.get(0); // 取出第一条指令，检查块头的合流值
            if (!phi.contains(" = phi i32 ") || head.lines.get(1).contains(" = phi ")) continue; // 块头只允许一个 i32 的 phi，第二条如果还是 phi 就跳过
            String state=phi.substring(0,phi.indexOf(" = ")); // 取等号左侧定义的结果名
            for (BasicBlock before:head.predecessors) { // 依次查看每个前驱，弄清从哪条边到达这里
                if (before==head || !terminator(before).equals("br label %"+head.name)) continue; // 检查块末跳转是否符合预期，有一项不合要求就跳到下一轮
                String seed=edgeValue(phi,before.name); // 从 phi 中找出来自前置块的标签的值
                if (seed==null || constant(seed)==null) continue; // 如果 seed 还没确定或 seed 的整数值还没确定时，跳过这一项
                int snapshot=ir.nextOptimized; // 取出 ir.nextOptimized，作为 snapshot
                Map<String,String> values=new LinkedHashMap<>(); // 建表记录当前可用的值
                List<String> code=new ArrayList<>(); // 准备存放将要生成的指令
                Set<String> seen=new HashSet<>(); // 用集合记录已经遇到的项
                values.put(state,seed); // 把 state 对应的值更新为 seed
                int decided=0; // 把 decided 设为 0
                BasicBlock b=head; // 把 head 作为当前的 b
                String result=null; // 暂时还没有找到结果
                walk: while (b!=before && seen.size()<6 && seen.add(b.name)) { // 检查数量和结构限制
                    for (int j=b==head?1:0;j<b.lines.size()-1;j++) { // 按下标逐行扫描当前块，注意末尾跳转和普通计算的分界
                        String line=b.lines.get(j); // 取出 b 的指令中下标为 j 的那一行
                        if (line.contains(" = phi ") || line.contains("alloca ") || line.contains("call ") // 检查是否涉及额外的内存分配
                                || line.contains("undef") || line.contains("poison")) break walk; // 退出这层循环，不再检查后面的项
                        int at=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
                        if (at<0) { // 这里处理这行没有定义新值的情况
                            if (!line.startsWith("store ")) break walk; // 如果这条指令不是写入，就停止这次查找
                            code.add(renameValues(line,values)); // 复制这条指令，同时换成当前路径的新名字
                            continue; // 跳过本轮剩下的代码，继续下一轮
                        } // 这个分支到这里结束
                        String rhs=renameValues(line.substring(at+3),values); // 按新旧名字对照表改写这一行的寄存器引用
                        String simplified=fold(rhs,Map.of()); // 折叠常量运算并化简冗余的布尔转换
                        String v=simplified.contains(" ")?ir.emit(code,simplified):simplified; // 根据条件决定是否生成额外的计算
                        values.put(line.substring(0,at),v); // 把这次算出的值记到 values，后面用同一名字就能取到
                    } // 本轮处理完，更新 j 再检查循环条件
                    if (code.size()>Math.min(budget,40)) break; // 检查数量和结构限制，满足条件时停止这次查找
                    String end=terminator(b),to; // 取出当前块的末行，再决定下一块是哪一个
                    if (end.startsWith("br label %")) to=end.substring(10); // 如果这条指令是无条件跳转，就去掉无条件跳转的前缀，取得目标标签
                    else { // 不是无条件跳转时，还要看能否判断条件的结果
                        Matcher test=COND.matcher(end); // 尝试提取分支条件以及真、假两个去向
                        if (!test.matches()) break; // 如果没有匹配到条件跳转，就停止这次查找
                        String bit=values.get(test.group(1)); // 按名字查找当前这一步可以使用的值
                        if (!"true".equals(bit) && !"false".equals(bit)) break; // 如果真与 bit 不同且假与 bit 不同，就停止这次查找
                        to=test.group(bit.equals("true")?2:3); // 从匹配结果中取出 test 匹配的内容
                        decided++; // 把 decided 加一
                    } // 这个分支到这里结束
                    if (to.equals(head.name)) { // 这里处理 to 与循环头的标签相同的情况
                        String next=edgeValue(phi,b.name); // 从 phi 中找出来自 b 的标签的值
                        if (next!=null && values.containsKey(next)) result=values.get(next); // 若 next 已经有值且 values 中有 next，就按名字查找当前这一步可以使用的值
                        break; // 退出这层循环，不再检查后面的项
                    } // 这个分支到这里结束
                    b=blocks.get(to); // 按跳转目标找对应的基本块
                } // 重新检查循环条件，决定是否继续
                if (decided<2 || result==null || result.equals(seed) || code.isEmpty()) { // 检查所需信息是否齐全
                    ir.nextOptimized=snapshot; // 把 snapshot 作为当前的 nextOptimized
                    continue; // 跳过本轮剩下的代码，继续下一轮
                } // 这个分支到这里结束
                String finalName=result; // 把 result 作为当前的 finalName
                if (code.stream().noneMatch(t->t.startsWith(finalName+" = select i1 "))) { // 确认新路径里生成了后面需要的那个选择结果
                    ir.nextOptimized=snapshot; // 把 snapshot 作为当前的 nextOptimized
                    continue; // 跳过本轮剩下的代码，继续下一轮
                } // 这个分支到这里结束
                budget-=code.size(); // 从剩余的额度中扣除本次用量
                before.lines.addAll(before.lines.size()-1,code); // 把这段指令接到 before 块
                head.lines.set(0,phi.replace("[ "+seed+", %"+before.name+" ]","[ "+result+", %"+before.name+" ]")); // 把改写后的内容放回循环头的指令的对应位置
                break; // 退出这层循环，不再检查后面的项
            } // 对 before 的处理结束，继续看下一项
        } // 对 head 的处理结束，继续看下一项
    } // specializeEntry 处理完毕

    void fusePhiEdges(Map<String,BasicBlock> blocks) { // 合并连续的 phi 汇合边并改写来源
        rebuildPredecessors(blocks); // 按当前的跳转目标重新登记每个基本块的前驱
        outer: for (BasicBlock b:new ArrayList<>(blocks.values())) { // 在块表副本上逐块检查，允许中途增删原图里的块
            if (b.predecessors.size()<2 || b.lines.size()<2 || !terminator(b).startsWith("br label %")) continue; // 如果 b 的前驱数少于 2 或 b 的指令数少于 2 或这条指令不是无条件跳转，就跳过这一项
            BasicBlock to=blocks.get(terminator(b).substring(10)); // 按跳转目标找对应的基本块
            if (to==b || !to.lines.get(0).contains(" = phi ")) continue; // 检查合流时各个输入的来源，有一项不合要求就跳到下一轮
            for (BasicBlock p:b.predecessors) // 依次查看每个前驱，弄清从哪条边到达这里
                if (p==to || !terminator(p).equals("br label %"+b.name)) continue outer; // 检查块末跳转是否符合预期
            Map<String,String> phis=new LinkedHashMap<>(); // 建表记录合流值及其输入
            for (String line:b.lines.subList(0,b.lines.size()-1)) { // 逐行检查计算部分，最后一条跳转单独处理
                int eq=line.indexOf(" = phi "); // 查找“= phi”首次出现的位置
                if (eq<0) continue outer; // 如果这行没有定义新值，就直接检查下一个外层候选
                phis.put(line.substring(0,eq),line); // 记下合流值及其输入
            } // 对 line 的处理结束，继续看下一项
            List<String> replacement=new ArrayList<>(); // 准备存放替换后的内容
            for (BasicBlock other:blocks.values()) { // 检查其他块有没有用到即将删除的中间结果
                if (other==b) continue; // 如果 other 等于 b，就跳过这一项
                for (String line:other.lines) { // 逐行检查 other 的指令
                    String check=line; // 把 line 作为检查块
                    if (other==to && line.contains(" = phi ")) { // 这里处理 other 等于 to 且 line 中有 “= phi”的情况
                        String input=edgeValue(line,b.name); // 从 phi 中找出来自 b 的标签的值
                        if (input==null) continue outer; // input 还没确定时，直接检查下一个外层候选
                        String original="[ "+input+", %"+b.name+" ]"; // 把各部分拼成 original 所需的文本
                        check=line.replace(original,""); // 只替换指定的那段文本，其他内容保持不变
                        List<String> from=new ArrayList<>(); // 准备存放来源信息
                        for (BasicBlock p:b.predecessors) { // 依次查看每个前驱，弄清从哪条边到达这里
                            String value=phis.containsKey(input)?edgeValue(phis.get(input),p.name):input; // 按“phis 中有 input”的判断结果选择当前值的取值
                            if (value==null || phis.containsKey(value)) continue outer; // 如果 value 还没确定或 phis 中有 value，就直接检查下一个外层候选
                            from.add("[ "+value+", %"+p.name+" ]"); // 为 phi 补上当前来边的值和标签
                        } // 对 p 的处理结束，继续看下一项
                        replacement.add(line.replace(original,String.join(", ",from))); // 更新这条指令中已改变的名字或跳转目标
                    } // 这个分支到这里结束
                    Matcher ref=REGISTER.matcher(check); // 准备找出这段文字里所有以 % 开头的名字
                    while (ref.find()) if (phis.containsKey(ref.group())) continue outer; // 在这条指令里继续查找寄存器名
                } // 对 line 的处理结束，继续看下一项
            } // 对 other 的处理结束，继续看下一项
            for (int j=0;j<replacement.size();j++) to.lines.set(j,replacement.get(j)); // 用 j 逐项遍历替换后的内容
            for (BasicBlock p:b.predecessors) // 依次查看每个前驱，弄清从哪条边到达这里
                p.lines.set(p.lines.size()-1,renameValues(terminator(p),Map.of("%"+b.name,"%"+to.name))); // 修改原指令引用的名字，保持定义和使用一致
            blocks.remove(b.name); // 从块表移除已被替代的 b 的标签
            rebuildPredecessors(blocks); // 按当前的跳转目标重新登记每个基本块的前驱
        } // 对 b 的处理结束，继续看下一项
    } // fusePhiEdges 处理完毕

    void cleanControlFlow(Map<String, BasicBlock> blocks) { // 条件已经是真或假时，只留下能走的那条路，顺便清理走不到的块
        for (BasicBlock block : blocks.values()) { // 第一遍只看各块末行，把常量条件改成直接跳转
            int last = block.lines.size() - 1; // last 是最后一条指令的下标，跳转只可能出现在块末
            Matcher branch = Pattern.compile("br i1 (true|false), label %([^,]+), label %(.+)").matcher(block.lines.get(last)); // 只匹配条件已经写成 true 或 false 的跳转，变量条件先不动
            if (branch.matches()) block.lines.set(last, "br label %" + (branch.group(1).equals("true") ? branch.group(2) : branch.group(3))); // 条件为真就只跳到第一个目标，为假就只跳到第二个目标
        } // 对 block 的处理结束，继续看下一项
        Set<String> reached = new LinkedHashSet<>(); // 从函数入口出发。能沿跳转到达的块才需要保留
        Deque<String> work = new ArrayDeque<>(); // 用栈保存已经发现但还没沿着跳转检查过的块名
        work.push(blocks.keySet().iterator().next()); // 从函数入口开始找真正能走到的块
        while (!work.isEmpty()) { // 还有没查过的块，就沿着它的跳转继续找
            String name = work.pop(); // 弹出下一个待访问的块名
            if (reached.add(name)) for (String next : successors(blocks.get(name))) work.push(next); // 第一次到达才把后继压栈，防止沿循环回边反复访问同一个块
        } // 栈空了，所有能从入口走到的块都已找到
        blocks.keySet().retainAll(reached); // 块表只留下从入口可达的标签，其他块整个删掉
        rebuildPredecessors(blocks); // 按当前的跳转目标重新登记每个基本块的前驱
        for (BasicBlock block : blocks.values()) { // 逐块核实 phi 输入，去掉已经不可能走到的来边
            Set<String> predecessors = new HashSet<>(); // 用集合记录能直接跳到这里的前驱块
            for (BasicBlock predecessor : block.predecessors) predecessors.add(predecessor.name); // 只取现在还能直接跳到这个块的前驱标签
            for (int i = 0; i < block.lines.size(); i++) { // 用 i 逐项遍历当前块的指令
                String line = block.lines.get(i); // 取出当前块的指令中下标为 i 的那一行
                if (!line.contains(" = phi ")) continue; // 普通指令不用按来源块选值，跳过它们
                List<String> inputs = new ArrayList<>(); // 为当前 phi 单独收集仍然有效的输入
                Matcher input = INCOMING.matcher(line); // 尝试匹配 phi 的值和来源块
                while (input.find()) if (predecessors.contains(input.group(2))) inputs.add(input.group()); // 逐对检查值和来源块，来源仍是前驱才保留这一对
                block.lines.set(i, line.substring(0, line.indexOf('[')) + String.join(", ", inputs)); // 保留 phi 的名字与类型，只重新拼接仍然可能到达的输入
            } // 本轮处理完，更新 i 再检查循环条件
        } // 对 block 的处理结束，继续看下一项
    } // cleanControlFlow 处理完毕

    String firstSuccessor(BasicBlock header,BasicBlock entry) { // 利用入口已知值推断首次会走的后继
        Matcher branch=COND.matcher(terminator(header)); // 尝试提取分支条件以及真、假两个去向
        if (!branch.matches()) return null; // 如果没有匹配到条件跳转，就返回 null
        Map<String,String> first=new LinkedHashMap<>(); // 用 first 保存对应关系，保留插入顺序
        for (String line:header.lines) { // 逐行检查头部的指令
            int eq=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            if (eq<0) continue; // 没有等号就没有新的定义，继续看下一条
            String dest=line.substring(0,eq); // 取等号左侧定义的结果名
            if (line.contains(" = phi i32 ")) { // 这里处理 line 中有 “= phi i32”的情况
                String val=edgeValue(line,entry.name); // 从 phi 中找出来自入口块的标签的值
                if (val!=null) first.put(dest,val); // 若 val 已经有值，就在 first 中记录 dest 对应 val
            } else if (dest.equals(branch.group(1))) { // 这里处理 dest 与分支条件相同的情况
                String condition=fold(renameValues(line.substring(eq+3),first),Map.of()); // 折叠常量运算并化简冗余的布尔转换
                if (condition.equals("true")) return branch.group(2); // 如果 condition 与真相同，就返回真分支标签
                if (condition.equals("false")) return branch.group(3); // 如果 condition 与假相同，就返回假分支标签
            } // 这个分支到这里结束
        } // 对 line 的处理结束，继续看下一项
        return null; // 没有找到合适的结果，交给调用者尝试其他办法
    } // firstSuccessor 处理完毕

    void hoistInvariants(Map<String, BasicBlock> blocks,boolean chooseLayout) { // 在安全时将循环不变量移到循环外部
        rebuildPredecessors(blocks); // 按当前的跳转目标重新登记每个基本块的前驱
        Map<String, Set<String>> domination = dominators(blocks); // 对各前驱的支配集合求交，迭代到稳定
        Map<String, Set<String>> loops = new LinkedHashMap<>(); // 建表记录循环及包含的块
        for (BasicBlock latch : blocks.values()) for (String head : successors(latch)) { // 逐块逐行检查函数里的指令
            if (!domination.get(latch.name).contains(head)) continue; // 循环头必须支配回跳块，也就是到回跳块前一定经过循环头
            Set<String> loop = loops.computeIfAbsent(head, key -> new LinkedHashSet<>(List.of(head))); // 查已有记录，还没有才创建并缓存，避免重复生成
            Deque<BasicBlock> work = new ArrayDeque<>(); // 准备存放还要检查的项
            if (!latch.name.equals(head)) work.push(latch); // 从回跳块开始逆着前驱寻找循环成员，遇到头块就停
            while (!work.isEmpty()) { // 只要工作栈里还有待处理的名字，就继续追踪
                BasicBlock current = work.pop(); // 从工作栈取出下一项，继续沿依赖往前找
                if (loop.add(current.name)) for (BasicBlock predecessor : current.predecessors) // 这里处理当前值的标签是第一次出现的情况
                    if (!predecessor.name.equals(head)) work.push(predecessor); // 继续向前查找，避免越过循环入口
            } // 重新检查循环条件，决定是否继续
        } // 对 head 的处理结束，继续看下一项
        if (chooseLayout) ir.matrices.apply(blocks,loops); // 若标记 chooseLayout 为真，就对可统一重写的矩阵交换行列寻址顺序
        MemoryFlow memory=new MemoryFlow(blocks.values()); // 分析地址关系和读取可复用的到达值
        List<String> heads = new ArrayList<>(loops.keySet()); // 复制 loops.keySet()，后面的修改只影响这份副本
        heads.sort((a, b) -> Integer.compare(loops.get(a).size(), loops.get(b).size())); // 按比较规则调整 heads 的处理顺序
        for (String head : heads) { // 从候选循环头中逐个取出 head
            Set<String> loop = loops.get(head); // 查找循环及包含的块，用 head 定位
            List<BasicBlock> outside = new ArrayList<>(); // 准备存放来自循环外部的项
            for (BasicBlock predecessor : blocks.get(head).predecessors) // 依次查看每个前驱，弄清从哪条边到达这里
                if (!loop.contains(predecessor.name)) outside.add(predecessor); // 若 loop 中没有前驱块的标签，就把 predecessor 加入 outside
            if (outside.size() != 1 || !successors(outside.get(0)).equals(List.of(head))) continue; // 检查各条跳转实际通向哪里，有一项不合要求就跳到下一轮
            BasicBlock preheader = outside.get(0); // 查找来自循环外部的项，用 0 定位
            String entered=firstSuccessor(blocks.get(head),preheader); // 利用入口已知值推断首次会走的后继
            Set<String> writes=new HashSet<>(); // 用集合记录写入信息
            boolean unknownWrite=false; // 把 unknownWrite 标为假
            Set<String> loopDefinitions = new HashSet<>(); // 用集合记录循环中定义的名字
            for (String name : loop) for (String line : blocks.get(name).lines) { // 从 loop 中逐个取出 name
                Matcher store=WRITE32.matcher(line); // 尝试匹配整数写入
                if (store.matches()) writes.add(store.group(2)); // 若匹配到整数写入，就把目标地址加入 writes
                else if (line.startsWith("store ") || (line.contains(" = call ") // 检查内存写入是否影响当前结果
                        && !ir.scalarCalls.readOnly(line.substring(line.indexOf(" = ")+3)))) unknownWrite=true; // 把 unknownWrite 标为真
                int equals = line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
                if (equals >= 0) loopDefinitions.add(line.substring(0, equals)); // 若这行定义了新值，就收集循环中定义的名字，留给后面统一处理
            } // 对 line 的处理结束，继续看下一项
            boolean changed; // 只要又移出一条计算，依赖它的下游计算就值得再检查
            do { // 先执行一遍，后面根据本轮有没有变化决定是否重来
                changed = false; // 开始新一轮，先清掉上次的改动标记
                for (String name : loop) { // 从 loop 中逐个取出 name
                    BasicBlock block = blocks.get(name); // 按跳转目标找当前块
                    List<String> kept = new ArrayList<>(); // 准备存放仍需保留的指令
                    for (String line : block.lines) { // 逐行检查当前块的指令
                        int equals = line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
                        if (equals < 0) { kept.add(line); continue; } // 这行没有定义新值时，把这条指令原样加入新列表，跳到下一轮
                        String rhs = line.substring(equals + 3); // 跳过等号和空格，只保留右侧的计算内容
                        boolean invariant = safeArithmetic(rhs); // 检查算术指令能否提前，特别检查除数
                        if ((name.equals(head) || name.equals(entered)) && ir.scalarCalls.accepts(rhs)) // 检查循环头与相邻块的关系
                            invariant=true; // 把 invariant 标为真
                        if (!unknownWrite && (name.equals(head) || name.equals(entered))) { // 检查循环头与相邻块的关系
                            if (rhs.startsWith("call ") && ir.scalarCalls.stable(rhs,memory,writes)) invariant=true; // 如果这条指令是调用且 stable 的检查通过，就把 invariant 标为真
                            Matcher load=READ32.matcher(line); // 尝试匹配整数读取
                            if (load.matches()) // 匹配到整数读取时，确认所有项都符合条件
                                invariant=writes.stream().allMatch(p->memory.separate(p,load.group(2))); // 确认所有项都符合条件
                        } // 这个分支到这里结束
                        Matcher use = REGISTER.matcher(rhs); // 准备找出这段文字里所有以 % 开头的名字
                        while (use.find()) if (loopDefinitions.contains(use.group())) invariant = false; // 在这条指令里继续查找寄存器名
                        if (invariant) { // 这里处理标记 invariant 为真的情况
                            preheader.lines.add(preheader.lines.size() - 1, line); // 把当前项加入前置块的指令
                            loopDefinitions.remove(line.substring(0, equals)); // 从 loopDefinitions 去掉对应项
                            changed = true; // 本轮成功外提了计算，下一轮再检查新的不变量
                        } else kept.add(line); // 把这条指令原样加入新列表
                    } // 对 line 的处理结束，继续看下一项
                    block.lines = kept; // 把整理后的指令写回 block 块
                } // 对 name 的处理结束，继续看下一项
            } while (changed); // 本轮有改动就再从头检查，直到没有变化
        } // 对 head 的处理结束，继续看下一项
    } // hoistInvariants 处理完毕

    private String expressionKey(String rhs) { // 为可比较表达式生成规范化的键
        Matcher commutative = Pattern.compile("((?:add|mul|and|or|xor|icmp eq|icmp ne) i[0-9]+) ([^,]+), (.+)").matcher(rhs); // 按指令格式识别比较条件和操作数
        if (commutative.matches() && commutative.group(2).compareTo(commutative.group(3)) > 0) // 交换律成立时才统一操作数顺序。例如 a+b 和 b+a 共用一个键
            return commutative.group(1) + " " + commutative.group(3) + ", " + commutative.group(2); // 交换两个操作数后用同一个键查表，例如 a+b 和 b+a
        return rhs; // 返回原来的表达式
    } // expressionKey 处理完毕

    void eliminateCommonExpressions(Map<String, BasicBlock> blocks, Map<String, String> aliases) { // 复用已经计算过且仍可用的表达式
        rebuildPredecessors(blocks); // 按当前的跳转目标重新登记每个基本块的前驱
        Map<String, Set<String>> domination = dominators(blocks); // 对各前驱的支配集合求交，迭代到稳定
        List<BasicBlock> order = new ArrayList<>(blocks.values()); // 先复制块列表，遍历时就可以安全地增删原图中的块
        order.sort((a, b) -> Integer.compare(domination.get(a.name).size(), domination.get(b.name).size())); // 先处理一定会经过的块，后面的块才能继承它已经算好的结果
        Map<String, Map<String, String>> available = new LinkedHashMap<>(); // 建表记录每个块可复用的表达式
        for (BasicBlock block : order) { // 按排好的顺序访问基本块
            String parent = null; // 暂时还没有找到上级块
            for (String name : domination.get(block.name)) { // 沿给定顺序依次检查 name 对应的内容
                if (name.equals(block.name)) continue; // 如果 name 与当前块的标签相同，就跳过这一项
                if (parent == null || domination.get(name).size() > domination.get(parent).size()) parent = name; // 检查数量和结构限制，符合条件时把 parent 改为 name
            } // 对 name 的处理结束，继续看下一项
            Map<String, String> expressions = parent == null ? new LinkedHashMap<>() // 复制一份再改，避免把本分支新算的值带到兄弟分支
                    : new LinkedHashMap<>(available.get(parent)); // 拷贝最近支配块的记录，当前分支新增的值不会影响别的分支
            List<String> kept = new ArrayList<>(); // 准备存放仍需保留的指令
            for (String line : block.lines) { // 逐行检查当前块的指令
                int equals = line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
                if (equals < 0) { kept.add(replaceValues(line, aliases)); continue; } // 这行没有定义新值时，替换旧名字后保留这条指令，跳到下一轮
                String name = line.substring(0, equals); // 取等号左侧定义的结果名
                String rhs = replaceValues(line.substring(equals + 3), aliases); // 沿 aliases 查到最终值，替换指令中的旧名字
                String previous = reusable(rhs) || ir.scalarCalls.accepts(rhs) // 首次出现就登记，已存在则取出之前保存的结果，条件不符就留空
                        ? expressions.putIfAbsent(expressionKey(rhs), name) : null; // 以统一顺序的表达式为键，命中时返回第一次计算的名字
                if (previous != null) aliases.put(name, canonical(previous, aliases)); // 若 previous 已经有值，就记住原名字对应的新值，改写后续引用时直接查表
                else kept.add(name + " = " + rhs); // 把结果名和改写后的表达式拼成一条指令
            } // 对 line 的处理结束，继续看下一项
            block.lines = kept; // 把整理后的指令写回 block 块
            available.put(block.name, expressions); // 记下每个块可复用的表达式，按当前块的标签查找
        } // 对 block 的处理结束，继续看下一项
    } // eliminateCommonExpressions 处理完毕

    private void addUses(String text, Set<String> live, Deque<String> work) { // 收集一条指令引用的值名
        Matcher matcher = REGISTER.matcher(text); // 准备找出这段文字里所有以 % 开头的名字
        while (matcher.find()) if (live.add(matcher.group())) work.push(matcher.group()); // 在这条指令里继续查找寄存器名
    } // addUses 处理完毕

    void eliminateDead(Collection<BasicBlock> blocks) { // 从必须保留的操作追踪依赖并移除死指令
        Map<String, String> definitions = new LinkedHashMap<>(); // 先记“谁定义了谁”，再从输出、跳转等必要操作反向找依赖
        Set<String> live = new HashSet<>(); // 用集合记录仍然需要的值
        Deque<String> work = new ArrayDeque<>(); // 准备存放还要检查的项
        for (BasicBlock block : blocks) for (String line : block.lines) { // 逐块逐行检查函数里的指令
            int equals = line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            if (equals < 0) addUses(line, live, work); // 若这行没有定义新值，就收集一条指令引用的值名
            else { // 有等号就先记下结果名是怎样定义的
                String name = line.substring(0, equals); // 取等号左侧定义的结果名
                String rhs = line.substring(equals + 3); // 跳过等号和空格，只保留右侧的计算内容
                definitions.put(name, rhs); // 按结果名记住生成它的指令，方便稍后反查
                if (rhs.startsWith("call ")) { // 这里处理这条指令是调用的情况
                    if (live.add(name)) work.push(name); // 即使没人接收返回值，调用本身也可能读输入或写输出
                } // 这个分支到这里结束
            } // 这个分支到这里结束
        } // 对 line 的处理结束，继续看下一项
        while (!work.isEmpty()) { // 只要工作栈里还有待处理的名字，就继续追踪
            String definition = definitions.get(work.pop()); // 从工作栈拿出一个还需要的值，找到生成它的指令，再标记它用到的值
            if (definition != null) addUses(definition, live, work); // 若 definition 已经有值，就收集一条指令引用的值名
        } // 重新检查循环条件，决定是否继续
        for (BasicBlock block : blocks) block.lines.removeIf(line -> { // 依次把每个基本块当成候选来检查，按条件从 block.lines 中删去不再需要的项
            int equals = line.indexOf(" = "); // 例如 b 只给 c 使用，而 c 也没有用途，那么 b 和 c 可以一起删掉
            return equals >= 0 && !live.contains(line.substring(0, equals)); // 检查是否包含需要检查的内容
        }); // 这个条目的处理结束
    } // eliminateDead 处理完毕
} // ControlFlow 的定义到这里结束


final class MemoryFlow { // 分析地址关系和读取可复用的到达值
    private static final Pattern GEP=Pattern.compile("(%\\w+) = getelementptr .+, ptr ([^,]+), .+"); // 定义正则，后面用来识别取地址指令
    private static final Pattern OFFSET=Pattern.compile("(%\\w+) = getelementptr i32, ptr ([^,]+), i64 (-?\\d+)"); // 定义正则，后面用来识别地址偏移
    private static final Pattern READ=Pattern.compile("(%\\w+) = load i32, ptr (\\S+)"); // 定义正则，后面用来识别读取指令
    private static final Pattern WRITE=Pattern.compile("store i32 ([^,]+), ptr (\\S+)"); // 定义正则，后面用来识别写入指令
    private static final Pattern PICK=Pattern.compile("(%\\w+) = select i1 (%\\w+), ptr ([^,]+), ptr (\\S+)"); // 定义正则，后面用来识别条件选择
    private record Pick(String condition,String left,String right) {} // 记录经条件选择的两个候选地址
    private record Location(String base, long index) {} // 用基址和相对下标标识存储位置
    private final Map<String,String> parent=new HashMap<>(); // 建表记录上一级的对应关系
    private final Map<String,Location> relative=new HashMap<>(); // 建表记录相对偏移
    private final Set<String> local=new HashSet<>(); // 用 local 收集不重复的项

    private static final Pattern CELL=Pattern.compile("(%\\w+) = getelementptr \\[(\\d+) x i32\\], ptr (%\\w+), i32 0, i32 (\\S+)"); // 定义正则，后面用来识别数组单元
    private static boolean inside(BasicBlock block,String index,String size) { // 从已知下标计算形式判断访问范围
        String key=index+" = "; // 把结果名和右侧计算拼成一条新的 IR 指令
        for (String line:block.lines) if (line.startsWith(key)) { // 逐行检查当前块的指令
            Matcher op=IR.BINARY.matcher(line.substring(key.length())); // 用 IR.BINARY 匹配这段指令文本
            if (!op.matches()) return false; // 如果没有匹配到模式 op，就返回假
            if (op.group(1).equals("srem") && op.group(3).equals(size)) return true; // 如果操作是 srem 且 op 匹配出的第 3 项与 size 相同，就返回真
            Integer n=IR.constant(op.group(3)); // 检查 op 匹配出的第 3 项能否直接读成整数常量
            return n!=null && op.group(2).equals(size) && // 检查运算类型和操作数
                    ((op.group(1).equals("sub") && n>0) || (op.group(1).equals("add") && n<0)); // 核对下标是在做正数减法还是加上负数
        } // 上面的情况会直接返回，其余情况继续往下判断
        if (block.predecessors.size()==1) { // 这里处理当前块的前驱正好有 1 个的情况
            BasicBlock pred=block.predecessors.get(0); // 取出第一个前驱，检查从哪里进入当前块
            Matcher br=IR.COND.matcher(IR.terminator(pred)); // 用 IR.COND 匹配前驱块的末行
            if (br.matches() && br.group(2).equals(block.name) && !br.group(3).equals(block.name)) { // 检查匹配到的操作数是否符合要求
                String test=br.group(1)+" = icmp "; // 把结果名和右侧计算拼成一条新的 IR 指令
                return pred.lines.contains(test+"slt i32 "+index+", "+size) // 检查是否包含需要检查的内容
                        || pred.lines.contains(test+"sgt i32 "+size+", "+index); // 比较换了左右位置时，size 大于 index 也能证明没越过上界
            } // 上面的情况会直接返回，其余情况继续往下判断
        } // 这个分支到这里结束
        return false; // 返回假，表示这个条件不成立
    } // inside 处理完毕

    private static boolean prefixOnly(Map<String,BasicBlock> blocks, String base,String cursor, // 检查消费者是否只读取已写好的前缀
                                      String dest,String pointer,String select,String store) { // 传入目标、指针、选择指令和写入，检查能否只保留前面的部分
        Map<String,BasicBlock> reads=new LinkedHashMap<>(); // 建表记录读取信息
        for (BasicBlock block:blocks.values()) for (String line:block.lines) { // 逐块逐行检查函数里的指令
            if (!line.contains(base)) continue; // 如果 line 中没有 base，就跳过这一项
            Matcher cell=CELL.matcher(line); // 尝试匹配数组单元
            if (cell.matches() && cell.group(3).equals(base)) { // 匹配到数组单元且 cell 匹配出的第 3 项与 base 相同时进入这个分支
                if (cell.group(1).equals(dest)) continue; // 如果 cell 匹配出的第 1 项与 dest 相同，就跳过这一项
                if (!inside(block,cell.group(4),cursor)) return false; // 如果 inside 的检查未通过，就返回假
                reads.put(cell.group(1),block); // 记下读取信息
                continue; // 跳过本轮剩下的代码，继续下一轮
            } // 这个分支到这里结束
            int a=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            Matcher v=IR.REGISTER.matcher(a<0?line:line.substring(a+3)); // 用 IR.REGISTER 匹配这段指令文本
            while (v.find()) if (v.group().equals(base)) return false; // 在这条指令里继续查找 v 的匹配项
        } // 对 line 的处理结束，继续看下一项
        int chosenUses=0; // 把 chosenUses 设为 0
        for (BasicBlock block:blocks.values()) for (String line:block.lines) { // 逐块逐行检查函数里的指令
            int a=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            Matcher v=IR.REGISTER.matcher(a<0?line:line.substring(a+3)); // 用 IR.REGISTER 匹配这段指令文本
            while (v.find()) { // 在这条指令里继续查找 v 的匹配项
                String name=v.group(); // 从匹配结果中取出 v 匹配的内容
                if ((name.equals(dest) && !line.equals(select)) || // 如果其他指令还需要这个结果，就不能随意截掉后半段
                        (name.equals(pointer) && (!line.equals(store) || ++chosenUses!=1))) return false; // 返回假，表示这个条件不成立
                if (reads.containsKey(name)) { // 这里处理 reads 中有 name 的情况
                    Matcher load=READ.matcher(line); // 尝试匹配读取指令
                    if (block!=reads.get(name) || !load.matches() || !load.group(2).equals(name)) return false; // 检查读取指令的格式和操作数，有一项不合要求就返回假
                } // 这个分支到这里结束
            } // 重新检查循环条件，决定是否继续
        } // 对 line 的处理结束，继续看下一项
        return chosenUses==1; // 判断 chosenUses 等于 1
    } // prefixOnly 处理完毕

    static void appendStore(Map<String,BasicBlock> blocks,IR.Loop l,Set<String> scratch,int trips) { // 当无用尾部不可见时简化条件追加写
        if (l.initial().size()!=2 || trips<=0 || scratch.isEmpty()) return; // 如果循环初值的数量不等于 2 或 trips 不超过 0 或 scratch 为空，就提前返回
        String count=null; // 暂时还没有找到次数
        for (String k:l.initial().keySet()) if (!k.equals(l.index())) count=k; // 逐个检查循环头里需要从上一轮传过来的值
        if (count==null || !"0".equals(l.initial().get(count))) return; // 如果 count 还没确定或 0 与 count 的初值不同，就提前返回
        List<String> code=l.body().lines; // 取出循环体中待处理的指令列表
        for (int i=0;i+1<code.size();i++) { // 用 i 逐项遍历将要生成的指令
            Matcher pick=PICK.matcher(code.get(i)),store=WRITE.matcher(code.get(i+1)); // 分别匹配条件选择和写入指令
            if (!pick.matches() || !store.matches() || !pick.group(1).equals(store.group(2))) continue; // 检查条件选择、写入指令的格式和操作数，有一项不合要求就跳到下一轮
            boolean left=scratch.contains(pick.group(4)); // 记下 scratch 里是否有 pick 匹配出的第 4 项
            if (!left && !scratch.contains(pick.group(3))) continue; // 如果左侧不符合条件且 scratch 中没有 pick 匹配出的第 3 项，就跳过这一项
            String dest=pick.group(left?3:4),flag=pick.group(2); // 取出被选中的地址和控制这次选择的条件
            String bump=" = select i1 "+flag+(left?", i32 1, i32 0":", i32 0, i32 1"); // 把结果名和右侧计算拼成一条新的 IR 指令
            boolean increases=false; // 把 increases 标为假
            for (String line:code) if (line.endsWith(bump)) { // 逐行扫描这段指令
                String increment=line.substring(0,line.length()-bump.length()); // 从 line 截出增量
                String offset=l.next().get(count)+" = add i32 "; // 把结果名和右侧计算拼成一条新的 IR 指令
                increases=code.contains(offset+count+", "+increment) || code.contains(offset+increment+", "+count); // 检查循环里的更新是不是按预期增加计数
                if (increases) break; // 如果标记 increases 为真，就停止这次查找
            } // 这个分支到这里结束
            if (!increases) continue; // 如果标记 increases 为假，就跳过这一项
            for (String line:code) { // 逐行扫描这段指令
                Matcher loc=CELL.matcher(line); // 尝试匹配数组单元
                if (!loc.matches() || !loc.group(1).equals(dest) || !loc.group(4).equals(count)) continue; // 检查数组单元的格式和操作数，有一项不合要求就跳到下一轮
                Integer n=IR.constant(loc.group(2)); // 检查 loc 匹配出的第 2 项能否直接读成整数常量
                String base=loc.group(3); // 取第 3 组内容作为基址
                if (n==null || n<trips || !blocks.get("entry").lines.contains(base+" = alloca ["+n+" x i32]")) return; // 检查是否涉及额外的内存分配，有一项不合要求就提前返回
                if (!prefixOnly(blocks,base,count,dest,pick.group(1),code.get(i),code.get(i+1))) return; // 如果 prefixOnly 的检查未通过，就提前返回
                code.set(i+1,"store i32 "+store.group(1)+", ptr "+dest); // 把这次更新的结果写回目标地址
                code.remove(i); // 从 code 去掉 i
                return; // 提前结束当前方法
            } // 对 line 的处理结束，继续看下一项
        } // 本轮处理完，更新 i 再检查循环条件
    } // appendStore 处理完毕

    MemoryFlow(Collection<BasicBlock> blocks) { // 收集地址来源、对象和相对位置关系
        for (BasicBlock block:blocks) for (String line:block.lines) { // 逐块逐行检查函数里的指令
            int alloca=line.indexOf(" = alloca "); // 查找“= alloca”首次出现的位置
            if (alloca>=0) local.add(line.substring(0,alloca)); // 若 alloca 至少为 0，就为需要单独保存的数据分配存储空间
            Matcher gep=GEP.matcher(line); // 尝试匹配取地址指令
            if (!gep.matches()) continue; // 如果没有匹配到取地址指令，就跳过这一项
            parent.put(gep.group(1),gep.group(2)); // 记下上一级的对应关系，按 gep 匹配出的第 1 项查找
            Matcher m=OFFSET.matcher(line); // 尝试匹配地址偏移
            if (m.matches()) { // 匹配到地址偏移，接着检查它的操作数
                long delta=Long.parseLong(m.group(3)); // 解析地址中的常量偏移，后面用于区分不同元素
                if (delta>=Integer.MIN_VALUE && delta<=Integer.MAX_VALUE) // delta 至少为整数下限且 delta 不超过整数上限时，记下相对偏移，按 m 匹配出的第 1 项查找
                    relative.put(m.group(1),new Location(m.group(2),delta)); // 记下相对偏移，按 m 匹配出的第 1 项查找
            } // 这一类指令的匹配处理完成
        } // 对 line 的处理结束，继续看下一项
    } // 构造完成，后面可以使用这个对象

    String root(String p) { // 沿基址映射回溯到根对象
        while (parent.containsKey(p)) p=parent.get(p); // 只要 parent 中有 p 就继续下一步
        return p; // 返回 p，供调用者继续使用
    } // root 处理完毕

    boolean separate(String p, String q) { // 利用偏移或独立对象证明两个地址分离
        if (p.equals(q)) return false; // 如果 p 与 q 相同，就返回假
        Location a=relative.getOrDefault(p,new Location(p,0)); // 优先查相对偏移，查不到就用 new Location(p,0)
        Location b=relative.getOrDefault(q,new Location(q,0)); // 优先查相对偏移，查不到就用 new Location(q,0)
        if (a.base.equals(b.base) && a.index!=b.index) return true; // 同一基址下两个确定且不同的下标对应不同单元
        String x=root(p), y=root(q); // 分别沿地址计算找到两个指针所属的原始对象
        if (!object(x) || !object(y)) return false; // 如果 object 的检查未通过或 object 的检查未通过，就返回假
        return !x.equals(y) && (local.contains(x) || local.contains(y) // 检查是否包含需要检查的内容
                || (x.startsWith("@") && y.startsWith("@"))); // 两个不同的全局对象也能分清，不会互相覆盖
    } // separate 处理完毕

    private boolean object(String p) { // 判断根指针是否代表一个已知对象
        return local.contains(p) || p.startsWith("@") || p.startsWith("%arg"); // 检查是否包含需要检查的内容
    } // object 处理完毕

    private String reachingValue(BasicBlock at,String ptr) { // 在可能覆盖读取的位置之前寻找可用值
        String value=null; // 暂时还没有找到当前值
        Set<BasicBlock> visited=new HashSet<>(); // 用集合记录已经访问过的名字
        Deque<BasicBlock> work=new ArrayDeque<>(at.predecessors); // 复制 at 的前驱，后面的修改只影响这份副本
        int budget=96; // 把剩余预算设为 96
        outer: while (!work.isEmpty()) { // 只要工作栈里还有待处理的名字，就继续追踪
            BasicBlock b=work.pop(); // 从工作栈取出下一项，继续沿依赖往前找
            if (b==at) return null; // 如果 b 等于 at，就返回 null
            if (!visited.add(b)) continue; // 如果 b 已经登记过，就跳过这一项
            for (int j=b.lines.size()-1;j>=0;j--) { // 用 j 从后往前检查，先看后面的结果再找前面的来源
                String line=b.lines.get(j); // 取出 b 的指令中下标为 j 的那一行
                if (--budget==0 || line.startsWith(ptr+" = ") || line.contains(" = call ")) return null; // 检查指针及访问位置，有一项不合要求就返回 null
                if (line.startsWith("store ")) { // 这里处理这条指令是写入的情况
                    Matcher w=WRITE.matcher(line); // 尝试匹配写入指令
                    if (!w.matches()) return null; // 如果没有匹配到写入指令，就返回 null
                    if (w.group(2).equals(ptr)) { // 这里处理 w 匹配出的第 2 项与 ptr 相同的情况
                        String stored=w.group(1); // 取第 1 组内容存入 stored
                        if (stored.equals("undef") || (value!=null && !value.equals(stored))) return null; // 检查所需信息是否齐全，有一项不合要求就返回 null
                        value=stored; // 把 stored 作为当前值
                        continue outer; // 跳过当前候选，继续外层循环
                    } // 这个分支到这里结束
                    if (!separate(w.group(2),ptr)) return null; // 如果 separate 的检查未通过，就返回 null
                } // 这个分支到这里结束
                Matcher read=READ.matcher(line); // 尝试匹配读取指令
                if (read.matches() && read.group(2).equals(ptr)) { // 匹配到读取指令且 read 匹配出的第 2 项与 ptr 相同时进入这个分支
                    if (value!=null && !value.equals(read.group(1))) return null; // 如果 value 已经有值且 value 与 read 匹配出的第 1 项不同，就返回 null
                    value=read.group(1); // 取第 1 组内容作为当前值
                    continue outer; // 跳过当前候选，继续外层循环
                } // 这个分支到这里结束
            } // 本轮处理完，更新 j 再检查循环条件
            if (b.predecessors.isEmpty()) return null; // 如果 b 的前驱为空，就返回 null
            work.addAll(b.predecessors); // 将 b 的前驱一起加入 work
        } // 重新检查循环条件，决定是否继续
        return value; // 返回当前值
    } // reachingValue 处理完毕

    void across(Collection<BasicBlock> blocks,Map<String,String> aliases) { // 沿控制流跨块传递已知的内存值
        Map<String,Integer> count=new HashMap<>(); // 建表记录出现次数
        for (BasicBlock b:blocks) for (String s:b.lines) { // 逐块逐行检查函数里的指令
            Matcher read=READ.matcher(s); // 尝试匹配读取指令
            if (read.matches()) count.merge(read.group(2),1,Integer::sum); // 若匹配到读取指令，就更新 count 中的记录，同一个键的结果需要合并
            Matcher write=WRITE.matcher(s); // 尝试匹配写入指令
            if (write.matches()) count.merge(write.group(2),1,Integer::sum); // 若匹配到写入指令，就更新 count 中的记录，同一个键的结果需要合并
        } // 对 s 的处理结束，继续看下一项
        for (BasicBlock b:blocks) { // 逐块尝试沿前驱寻找已经写好的值
            Set<String> defined=new HashSet<>(); // 用集合记录已定义的名字
            for (String line:b.lines) { // 逐行检查 b 的指令
                if (line.startsWith("store ") || line.contains(" = call ")) break; // 如果这条指令是写入或 line 中有 “= call”，就停止这次查找
                int eq=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
                if (eq>=0) defined.add(line.substring(0,eq)); // 若这行定义了新值，就收集已定义的名字，留给后面统一处理
                Matcher load=READ.matcher(line); // 尝试匹配读取指令
                if (!load.matches() || defined.contains(load.group(2)) || count.get(load.group(2))<2) continue; // 检查读取指令的格式和操作数，有一项不合要求就跳到下一轮
                String old=reachingValue(b,load.group(2)); // 在可能覆盖读取的位置之前寻找可用值
                if (old!=null) aliases.put(load.group(1),old); // 若 old 已经有值，就登记替换关系，后面用 old 代替 load 匹配出的第 1 项
            } // 对 line 的处理结束，继续看下一项
        } // 对 b 的处理结束，继续看下一项
    } // across 处理完毕

    void forward(Collection<BasicBlock> blocks, Map<String,String> aliases) { // 转发可确认未被破坏的读取结果
        for (BasicBlock b:blocks) { // 逐块检查先写后读、重复读以及被后续写入覆盖的情况
            Map<String,String> values=new HashMap<>(); // 建表记录当前可用的值
            Map<String,Pick> choices=new HashMap<>(); // 建表记录条件选择对应的值
            Map<String,Integer> pending=new HashMap<>(); // 建表记录还没处理的内容
            List<String> out=new ArrayList<>(); // 准备存放新生成的指令
            for (String line:b.lines) { // 逐行检查 b 的指令
                Matcher m=READ.matcher(line), w=WRITE.matcher(line); // 分别匹配读取指令和写入指令
                Matcher choice=PICK.matcher(line); // 尝试匹配条件选择
                if (choice.matches()) choices.put(choice.group(1),new Pick(choice.group(2),choice.group(3),choice.group(4))); // 若匹配到条件选择，就记下条件选择对应的值
                if (m.matches()) { // 匹配到读取指令时进入这个分支
                    String p=m.group(2); // 取第 2 组内容存入 p
                    String val=values.putIfAbsent(p,m.group(1)); // 首次出现就登记，已存在则取出之前保存的结果
                    if (val!=null && !val.equals("undef")) { // 这里处理 val 已经有值且 val 与 “undef” 不同的情况
                        aliases.put(m.group(1),val); // 登记替换关系，后面用 val 代替 m 匹配出的第 1 项
                        continue; // 跳过本轮剩下的代码，继续下一轮
                    } // 这个分支到这里结束
                    Pick pick=choices.get(p); // 查找条件选择对应的值，用 p 定位
                    if (pick!=null) { // 这里处理 pick 已经有值的情况
                        String x=values.get(pick.left), y=values.get(pick.right); // 两个候选地址分别查一次，看看读到的内容能否确定
                        if (x!=null && y!=null && !x.equals("undef") && !y.equals("undef")) { // 这里处理 x 已经有值且 y 已经有值且 x 与 “undef” 不同且 y 与 “undef” 不同的情况
                            out.add(m.group(1)+" = select i1 "+pick.condition+", i32 "+x+", i32 "+y); // 用 select 根据条件选出要保留的值
                            continue; // 跳过本轮剩下的代码，继续下一轮
                        } // 这个分支到这里结束
                    } // 这个分支到这里结束
                    pending.keySet().removeIf(q -> !separate(p,q)); // 按条件从 pending.keySet() 中删去不再需要的项
                } else if (w.matches()) { // 匹配到写入指令，接着检查它的操作数
                    String p=w.group(2); // 取第 2 组内容存入 p
                    Integer earlier=pending.put(p,out.size()); // 记下这次写入的位置，并取出前一次可能被覆盖的写入
                    if (earlier!=null) out.set(earlier,null); // 若 earlier 已经有值，就把改写后的内容放回新生成的指令的对应位置
                    values.keySet().removeIf(q -> !separate(p,q)); // 按条件从 values.keySet() 中删去不再需要的项
                    values.put(p,w.group(1)); // 把 p 对应的值更新为 w 匹配出的第 1 项
                } else if (line.contains(" = call ") || line.startsWith("store ") || line.contains(" = load ")) { // 这里处理 line 中有 “= call”或这条指令是写入或 line 中有 “= load”的情况
                    pending.clear(); // 清空还没处理的内容，避免沿用上次的记录
                    values.clear(); // 清空当前可用的值，避免沿用上次的记录
                } // 这个分支到这里结束
                out.add(line); // 把这条指令原样加入新列表
            } // 对 line 的处理结束，继续看下一项
            out.removeIf(Objects::isNull); // 按条件从 out 中删去不再需要的项
            b.lines=out; // 把整理后的指令写回 b 块
        } // 对 b 的处理结束，继续看下一项
    } // forward 处理完毕
} // MemoryFlow 的定义到这里结束

final class LoopStorage { // 将合法的循环内存更新提升为循环携带值
    private final Optimizer ir; // 保存共享的优化器，生成临时名和调用其他优化时用它
    private final MemoryFlow flow; // 用内存分析判断循环里两次访问会不会碰到同一位置
    private final BasicBlock entry; // 保留函数入口块，查局部分配和添加准备指令时要用
    private String scratch; // 暂存不应该真的写入目标时可用的备用地址
    LoopStorage(Optimizer generator,Map<String,BasicBlock> blocks) { // 保存基本块、入口和内存分析结果
        ir=generator; // 把 generator 作为当前的 ir
        flow=new MemoryFlow(blocks.values()); // 分析地址关系和读取可复用的到达值
        entry=blocks.get("entry"); // 找到入口块，查看函数开始时的指令
    } // 构造完成，后面可以使用这个对象

    private record Access(boolean write,String ptr,String value,String text) {} // 描述一条读写指令及其指针和操作数
    private record Plan(Access read,Access write) {} // 将可能提升的一次读取与一次写入配对

    private boolean shortLimit(BasicBlock before,Map<String,String> initial,String expression) { // 检查循环界是否满足短循环条件
        Matcher cmp=COMPARE.matcher(expression); // 尝试提取比较方式和左右两个操作数
        if (!cmp.matches() || !(cmp.group(1).equals("slt") || cmp.group(1).equals("sle")) // 检查整数比较的格式和操作数
                || !"0".equals(initial.get(cmp.group(2)))) return false; // 返回假，表示这个条件不成立
        String prefix=cmp.group(3)+" = "; // 把结果名和右侧计算拼成一条新的 IR 指令
        for (String line:before.lines) if (line.startsWith(prefix)) { // 逐行检查前置块的指令
            Matcher op=BINARY.matcher(line.substring(prefix.length())); // 按整数二元运算的格式匹配，提取运算符和左右两项
            if (!op.matches() || !op.group(1).equals("srem")) return false; // 如果没有匹配到整数二元运算或操作不是 srem，就返回假
            Integer d=constant(op.group(3)); // 检查右操作数能否直接读成整数常量
            return d!=null && Math.abs((long)d)<=16; // 检查所需信息是否齐全
        } // 上面的情况会直接返回，其余情况继续往下判断
        return false; // 返回假，表示这个条件不成立
    } // shortLimit 处理完毕

    private String guarded(String ptr,String flag,List<String> pre) { // 未进入有效路径时选择安全的临时槽
        if (flag==null) return ptr; // flag 还没确定时，返回 ptr
        if (scratch==null) { // 这里处理 scratch 还没确定的情况
            scratch=ir.fresh(); // 分配一个新的 %p6opt 名字，避免和原有结果冲突
            entry.lines.add(0,"store i32 0, ptr "+scratch); // 把这次更新的结果写回目标地址
            entry.lines.add(0,scratch+" = alloca i32"); // 为临时数据分配局部空间
        } // 这个分支到这里结束
        return ir.emit(pre,"select i1 "+flag+", ptr "+ptr+", ptr "+scratch); // 用 select 根据条件选出要保留的值，返回结果名
    } // guarded 处理完毕

    boolean promote(Map<String,BasicBlock> blocks,BasicBlock h,String knownFirst) { // 检查读写依赖，生成入口值、phi 和写回
        int last=h.lines.size()-2; // 用 h 的指令数减去 2，算出末项
        if (last<1 || last>6 || h.predecessors.size()!=2) return false; // 如果 last 小于 1 或 last 大于 6 或 h 的前驱并非恰好 2 个，就放弃这次改写
        Matcher br=COND.matcher(terminator(h)); // 尝试提取分支条件以及真、假两个去向
        if (!br.matches()) return false; // 如果没有匹配到条件跳转，就放弃这次改写
        BasicBlock body=blocks.get(br.group(2)), exit=blocks.get(br.group(3)); // 分清继续循环时执行的块和退出时到达的块
        if (body==exit || body==h || exit==h || body.predecessors.size()!=1 || body.lines.size()>36 // 检查块的前驱和跳转关系
                || !terminator(body).equals("br label %"+h.name) || !h.predecessors.contains(body)) return false; // 未满足 promote 的要求，交回调用者处理
        BasicBlock from=h.predecessors.get(h.predecessors.get(0)==body?1:0); // 取出对应的前驱，检查从哪里进入当前块
        if (from==h || from==exit || !terminator(from).equals("br label %"+h.name)) return false; // 检查块末跳转是否符合预期，有一项不合要求就放弃这次改写
        if (knownFirst!=null && !knownFirst.equals(body.name)) return false; // 如果 knownFirst 已经有值且 knownFirst 与循环体的标签不同，就放弃这次改写
        List<Access> memory=new ArrayList<>(); // 准备存放仍然可以复用的内存值
        while (last>0) { // 只要 last 大于 0 就继续下一步
            Matcher r=READ32.matcher(h.lines.get(last)); // 尝试匹配整数读取
            if (!r.matches()) break; // 如果没有匹配到整数读取，就停止这次查找
            memory.add(new Access(false,r.group(2),r.group(1),h.lines.get(last--))); // 收集仍然可以复用的内存值，留给后面统一处理
        } // 重新检查循环条件，决定是否继续
        int headerReads=memory.size(); // 统计仍然可以复用的内存值的数量
        if (last<1 || headerReads>2) return false; // 如果 last 小于 1 或 headerReads 大于 2，就放弃这次改写
        String test=h.lines.get(last),prefix=br.group(1)+" = "; // 找到控制循环的比较指令和它定义的结果名
        if (!test.startsWith(prefix) || !COMPARE.matcher(test.substring(prefix.length())).matches()) return false; // 如果 test 不以 prefix 开头或没有匹配到整数比较，就放弃这次改写
        Map<String,String> init=new LinkedHashMap<>(); // 建表记录初始值
        for (int i=0;i<last;i++) { // 循环变量 i 从 0 开始，i 小于 last 时继续
            String line=h.lines.get(i); // 取出 h 的指令中下标为 i 的那一行
            int at=line.indexOf(" = phi i32 "); // 查找“= phi i32”首次出现的位置
            if (at<0) return false; // 如果这行没有定义新值，就放弃这次改写
            String x=edgeValue(line,from.name); // 从 phi 中找出来自 from 的标签的值
            if (x==null || x.equals("undef")) return false; // 如果 x 还没确定或 x 与 “undef” 相同，就放弃这次改写
            init.put(line.substring(0,at),x); // 把这次算出的值记到 init，后面用同一名字就能取到
        } // 本轮处理完，更新 i 再检查循环条件

        Set<String> local=new HashSet<>(init.keySet()); // 复制 init.keySet()，后面的修改只影响这份副本
        List<String> readers=new ArrayList<>(); // 准备存放使用读取结果的位置
        boolean division=false; // 把 division 标为假
        for (String line:body.lines.subList(0,body.lines.size()-1)) { // 逐行检查计算部分，最后一条跳转单独处理
            if (line.contains(" = srem ") || line.contains(" = sdiv ")) division=true; // 如果 line 中有 “= srem”或 line 中有 “= sdiv”，就把 division 标为真
            Matcher r=READ32.matcher(line),w=WRITE32.matcher(line); // 分别匹配整数读取和整数写入
            int at=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            if (at>=0) local.add(line.substring(0,at)); // 若这行定义了新值，就把当前结果加入 local
            if (r.matches()) memory.add(new Access(false,r.group(2),r.group(1),line)); // 若匹配到整数读取，就收集仍然可以复用的内存值，留给后面统一处理
            else if (w.matches()) memory.add(new Access(true,w.group(2),w.group(1),line)); // 若匹配到整数写入，就收集仍然可以复用的内存值，留给后面统一处理
            else if (at<0 || line.contains(" = load ") || line.contains(" = phi ")) return false; // 如果这行没有定义新值或 line 中有 “= load”或 line 中有 “= phi”，就放弃这次改写
            else if (line.contains(" = call ")) { // 这里处理 line 中有 “= call”的情况
                String rhs=line.substring(at+3); // 跳过等号和空格，只保留右侧的计算内容
                if (!ir.scalarCalls.readOnly(rhs)) return false; // 如果调用可能写入内存，就放弃这次改写
                if (!ir.scalarCalls.accepts(rhs)) readers.add(rhs); // 若不能复用该标量函数的调用结果，就把当前项加入使用读取结果的位置
            } // 这个分支到这里结束
        } // 对 line 的处理结束，继续看下一项
        List<Plan> plans=new ArrayList<>(); // 准备存放候选方案
        outer: for (int i=0;i<memory.size();i++) { // 用 i 逐项遍历仍然可以复用的内存值
            Access r=memory.get(i); // 查找仍然可以复用的内存值，用 i 定位
            if (r.write || local.contains(r.ptr) || r.ptr.equals("undef")) continue; // 检查指针及访问位置，有一项不合要求就跳到下一轮
            for (String call:readers) // 从使用读取结果的位置中逐个取出 call
                if (!ir.scalarCalls.stable(call,flow,List.of(r.ptr))) continue outer; // 如果 stable 的检查未通过，就直接检查下一个外层候选
            Access update=null; // 暂时还没有找到更新值
            for (int j=0;j<memory.size();j++) { // 用 j 逐项遍历仍然可以复用的内存值
                Access other=memory.get(j); // 查找仍然可以复用的内存值，用 j 定位
                if (j==i) continue; // 如果 j 等于 i，就跳过这一项
                if (r.ptr.equals(other.ptr)) { // 这里处理 r.ptr 与 other.ptr 相同的情况
                    if (j<i || !other.write || update!=null) continue outer; // 检查所需信息是否齐全
                    update=other; // 把 other 作为更新值
                } else if (other.write && !flow.separate(r.ptr,other.ptr)) continue outer; // 检查指针及访问位置
            } // 本轮处理完，更新 j 再检查循环条件
            if (update!=null) for (Access other:memory) // 这里处理 update 已经有值的情况
                if (other!=r && other!=update && !flow.separate(r.ptr,other.ptr)) continue outer; // 检查指针及访问位置
            if (update==null && i>=headerReads && division) continue; // 检查循环头与相邻块的关系，满足条件时跳到下一轮
            plans.add(new Plan(r,update)); // 收集候选方案，留给后面统一处理
            if (plans.size()==2) break; // 如果候选方案的数量等于 2，就停止这次查找
        } // 本轮处理完，更新 i 再检查循环条件
        if (plans.isEmpty() || plans.size()<headerReads) return false; // 如果候选方案为空或候选方案的数量小于 headerReads，就放弃这次改写
        for (int i=0;i<headerReads;i++) if (plans.get(i).read!=memory.get(i)) return false; // 循环变量 i 从 0 开始，i 小于 headerReads 时继续
        if (knownFirst==null && shortLimit(from,init,test.substring(prefix.length()))) return false; // 如果 knownFirst 还没确定且 shortLimit 的检查通过，就放弃这次改写
        List<String> pre=from.lines; // 取出 from 中待处理的指令列表
        String end=pre.remove(pre.size()-1); // 移除 pre.size()-1，把取出的内容留给 end
        String flag=knownFirst==null && plans.size()>headerReads // 换成这份副本的名字，再生成对应的指令，条件不符就留空
                ? ir.emit(pre,renameValues(test.substring(prefix.length()),init)) : null; // 换成这份副本的名字，再生成对应的指令
        List<String> commit=new ArrayList<>(); // 准备存放最后要提交的结果
        for (Plan plan:plans) { // 从候选方案中逐个取出 plan
            Access r=plan.read,w=plan.write; // 取出同一位置对应的读取和写入
            boolean inHeader=h.lines.remove(r.text); // 移除 r.text，把取出的内容留给 inHeader
            String ptr=guarded(r.ptr,inHeader?null:flag,pre); // 未进入有效路径时选择安全的临时槽
            if (!inHeader) body.lines.remove(r.text); // 若标记 inHeader 为假，就从 body.lines 去掉 r.text
            if (w==null) pre.add(r.value+" = load i32, ptr "+ptr); // 若 w 还没确定时，从 ptr 指向的位置读出保存的值
            else { // 有更新的单元需要把新值沿回边带到下一轮
                String first=ir.emit(pre,"load i32, ptr "+ptr); // 从 ptr 指向的位置读出保存的值
                body.lines.remove(w.text); // 从 body.lines 去掉 w.text
                h.lines.add(0,r.value+" = phi i32 [ "+first+", %"+from.name+" ], [ "+w.value+", %"+body.name+" ]"); // 为每条来边列出对应的值，运行时只取其中一个
                commit.add("store i32 "+r.value+", ptr "+ptr); // 把这次更新的结果写回目标地址
            } // 这个分支到这里结束
        } // 对 plan 的处理结束，继续看下一项
        pre.add(end); // 把 end 加入 pre
        if (!commit.isEmpty()) { // 这里处理最后要提交的结果不为空的情况
            BasicBlock out=new BasicBlock("p6flush"+ir.fresh().substring(6)); // 新建保存 out 路径指令的基本块
            out.lines.addAll(commit); // 把最后要提交的结果接到 out 块
            out.lines.add("br label %"+exit.name); // 让当前块直接跳到 exit
            h.lines.set(h.lines.size()-1,renameValues(terminator(h),Map.of("%"+exit.name,"%"+out.name))); // 修改原指令引用的名字，保持定义和使用一致
            for (int j=0;j<exit.lines.size() && exit.lines.get(j).contains(" = phi ");j++) // 按下标逐行扫描当前块，注意末尾跳转和普通计算的分界
                exit.lines.set(j,exit.lines.get(j).replace(", %"+h.name+" ]",", %"+out.name+" ]")); // 更新这条指令中已改变的名字或跳转目标
            blocks.put(out.name,out); // 把 out 按标签加入块表
        } // 这个分支到这里结束
        return true; // 告诉调用者这次尝试成功了
    } // promote 处理完毕
} // LoopStorage 的定义到这里结束
