package impl; 

import java.util.*; 
import java.util.regex.*; 


final class IR { 
    private IR() {} 
    static final Type INT = new Type("i32", null, List.of()); 
    record Field(String name, Type type) {} 
    record Type(String llvm, Type element, List<Field> fields) {} // 描述 LLVM 类型、数组元素和结构体字段
    static final Pattern REGISTER = Pattern.compile("%[A-Za-z_.$][A-Za-z0-9_.$]*"); // 匹配完整的 %名字，避免把 %v1 误改到 %v10 里
    static final Pattern TARGET = Pattern.compile("label %([A-Za-z0-9_.$]+)"); // 从跳转指令中提取 label 后面的目标块名
    static final Pattern SLOT = Pattern.compile("(%v[0-9]+) = alloca i32"); // 这里只认前端生成的 %v数字 形式的 i32 栈槽。数组元素要另外分析
    static final Pattern LOAD = Pattern.compile("(%v[0-9]+) = load i32, ptr (%v[0-9]+)"); // 读取局部整数时，第一组是结果名，第二组是槽名
    static final Pattern STORE = Pattern.compile("store i32 ([^,]+), ptr (%v[0-9]+)"); // 写入局部整数时，第一组是写入值，第二组是槽名
    static final Pattern INCOMING = Pattern.compile("\\[ (<[^>]+>|[^,]+), %([^ ]+) \\]"); // phi 先写值，后写块的来源
    static final Pattern BINARY = Pattern.compile("(add|sub|mul|sdiv|srem|shl) i32 ([^,]+), (.+)"); // 从整数运算中取出运算符和左右操作数
    static final Pattern COMPARE = Pattern.compile("icmp (eq|ne|slt|sle|sgt|sge) i32 ([^,]+), (.+)"); // 识别相等、不等和有符号大小比较
    static final Pattern EXTEND = Pattern.compile("zext i1 (.+) to i32"); // 找到整数扩展之前的布尔值，方便消除重复判断

    static final class BasicBlock { //入口值、末次赋值和 phi
        final String name; 
        final List<BasicBlock> predecessors = new ArrayList<>(); // 前驱
        final Map<String, String> finalValues = new LinkedHashMap<>(); // 传入给后继的，末次赋值
        final Map<String, String> entryValues = new LinkedHashMap<>(); // 沿循环，保存入口递归
        final List<Phi> phis = new ArrayList<>(); // 先收集需要的 phi，等输入补齐后再放到块头
        List<String> lines = new ArrayList<>(); // 按执行顺序保存指令，末行决定下一步去哪
        BasicBlock(String name) { this.name = name; } // 以标签名初始化基本块
    } 

    static final class Phi { // 用前驱名到操作数的映射表示一个合流值
        final String name; // phi 定义的新结果名，例如 %p6phi0
        final Map<String, String> inputs = new LinkedHashMap<>(); // 例如从 b0 来取 10，从 b1 来取 20，键是块名，值是对应的操作数
        Phi(String name) { this.name = name; } // 设置待定义的结果名
        String render() { // 把各条输入边序列化为 phi i32 指令
            List<String> values = new ArrayList<>(); // 准备逐个拼接每条来边带来的值
            inputs.forEach((block, value) -> values.add("[ " + value + ", %" + block + " ]")); // 按 LLVM 语法把每个输入写成 [ 值, %来源块 ]
            return name + " = phi i32 " + String.join(", ", values); // 在结果名后面拼上 phi i32 和全部输入
        } // render 处理完毕
    } // Phi 的定义到这里结束

    static final Pattern COND = Pattern.compile("br i1 (%\\w+), label %(\\w+), label %(\\w+)"); // 定义正则，后面用来识别条件跳转
    static final Pattern RECORD_ARRAY = Pattern.compile("(%v\\d+) = alloca \\[(\\d+) x %struct\\.(\\w+)\\]"); // 定义正则，后面用来识别结构体数组分配
    static final Pattern RECORD_ITEM = Pattern.compile("(%\\w+) = getelementptr \\[\\d+ x %struct\\.\\w+\\], ptr (%\\w+), i32 0, i32 (.+)"); // 定义正则，后面用来识别结构体数组元素的地址
    static final Pattern RECORD_FIELD = Pattern.compile("(%\\w+) = getelementptr %struct\\.\\w+, ptr (%\\w+), i32 0, i32 (\\d+)"); // 定义正则，后面用来识别结构体字段的地址
    static String terminator(BasicBlock b) { // 取出基本块的最后一条指令
        return b.lines.get(b.lines.size() - 1); // 直接取最后一行，通常是 br 或 ret
    } // terminator 处理完毕

    static boolean safeArithmetic(String rhs) { // 检查算术指令能否提前，特别检查除数
        if (!reusable(rhs)) return false; // 连重复使用都不允许的指令不能提前执行
        if (!rhs.startsWith("sdiv ") && !rhs.startsWith("srem ")) return true; // 除法和取余还要再检查除数，其他已经通过 reusable 的计算可以提前
        Matcher op=BINARY.matcher(rhs); // 对除法和取余继续检查右操作数
        Integer d=op.matches()?constant(op.group(3)):null; // 尝试判断除数是不是固定的整数
        return d!=null && d!=0 && d!=-1; // 这里保守地排除未知除数、零和可能导致有符号溢出的负一
    } // safeArithmetic 处理完毕

    static String edgeValue(String line, String pred) { // 从 phi 文本取出指定前驱对应的值
        Matcher m = INCOMING.matcher(line); // 按方括号匹配 phi 的一对输入，里面有值和来源块
        while (m.find()) if (m.group(2).equals(pred)) return m.group(1); // 逐个检查来边，标签和 pred 相同就返回该边传入的值
        return null; // 没有找到这条前驱边对应的输入
    } // edgeValue 处理完毕

    static final Pattern READ32 = Pattern.compile("(%\\w+) = load i32, ptr (\\S+)"); // 定义正则，后面用来识别整数读取
    static final Pattern WRITE32 = Pattern.compile("store i32 ([^,]+), ptr (\\S+)"); // 定义正则，后面用来识别整数写入

    static Integer constant(String value) { // 尝试把十进制操作数解释为整数常量
        if (!value.matches("-?[0-9]+")) return null; // 变量名不能直接当成常量，这里只认带可选负号的十进制数字
        try { return (int) Long.parseLong(value); } // 先按 long 解析，再取 i32 对应的 32 位
        catch (NumberFormatException exception) { return null; } // 超出 long 能解析的范围时，当作未知值处理
    } // constant 处理完毕

    static List<String> successors(BasicBlock block) { // 从终结指令提取后继块并去重
        List<String> result = new ArrayList<>(); // 收集这个基本块能直接跳去的所有目标
        Matcher target = TARGET.matcher(block.lines.get(block.lines.size() - 1)); // 只需要在末尾跳转指令里寻找标签
        while (target.find()) if (!result.contains(target.group(1))) result.add(target.group(1)); // 对同一个目标只登记一次，避免重复计算前驱
        return result; // 返回后继列表，遇到 ret 时列表为空
    } // successors 处理完毕

    static String renameValues(String text, Map<String, String> names) { // 按映射替换完整的寄存器标识符
        Matcher matcher = REGISTER.matcher(text); // 准备找出这段文字里所有以 % 开头的名字
        StringBuilder output = new StringBuilder(); // 准备拼接要输出的文本
        while (matcher.find()) matcher.appendReplacement(output, Matcher.quoteReplacement(names.getOrDefault(matcher.group(), matcher.group()))); // 一次匹配完整的寄存器名，避免替换 %v1 时误改 %v10
        matcher.appendTail(output); // 把最后一个寄存器名之后的文字也接回去
        return output.toString(); // 返回换名后的完整指令
    } // renameValues 处理完毕

    static void rebuildPredecessors(Map<String, BasicBlock> blocks) { // 清空旧前驱，再从所有后继关系反推前驱
        for (BasicBlock block : blocks.values()) block.predecessors.clear(); // 跳转可能刚被修改，所以先清空旧边，再从每个块的末行反推来源
        for (BasicBlock block : blocks.values()) for (String name : successors(block)) // 遍历每条跳转，在目标块的前驱列表里记下来源
            blocks.get(name).predecessors.add(block); // 取出目标块，把发出跳转的块加到它的前驱中
    } // rebuildPredecessors 处理完毕

    static Map<String, Set<String>> dominators(Map<String, BasicBlock> blocks) { // 对各前驱的支配集合求交，迭代到稳定
        Map<String, Set<String>> result = new LinkedHashMap<>(); // 块名对应一组支配它的块，也就是到这里之前一定经过的块
        String entry = blocks.keySet().iterator().next(); // 有序表的第一项就是函数入口
        for (String name : blocks.keySet()) // 分别初始化每个块的支配集合
            result.put(name, name.equals(entry) ? new LinkedHashSet<>(List.of(entry)) : new LinkedHashSet<>(blocks.keySet())); // 入口只受自己支配，其他块先从全集开始逐步排除
        boolean changed; // 记录这一轮有没有任何块的支配集合发生变化
        do { // 至少检查一遍，直到所有集合都稳定
            changed = false; // 每一轮从尚未发现变化开始
            for (BasicBlock block : blocks.values()) { // 要找的是每条路径上都经过的块，所以取交集
                if (block.name.equals(entry)) continue; // 入口的支配集合一开始就确定了，不必再算
                Set<String> set = new LinkedHashSet<>(blocks.keySet()); // 从全部候选块开始，逐条来边做排除
                for (BasicBlock predecessor : block.predecessors) set.retainAll(result.get(predecessor.name)); // 只有每个前驱都一定经过的块，才是这里的必经块
                set.add(block.name); // 当前块也支配自己
                if (!set.equals(result.get(block.name))) { result.put(block.name, set); changed = true; } // 算出的必经块集合变了就替换旧集合，并要求再跑一轮
            } // 对 block 的处理结束，继续看下一项
        } while (changed); // 如果还有变化，继续把新的支配关系传给后继
        return result; // 返回每个块的必经块集合，跨块复用表达式要靠它
    } // dominators 处理完毕

    record Span(long lo, long hi) { // 表示有符号整数可能落入的闭区间
        static final Span FULL=new Span(Integer.MIN_VALUE,Integer.MAX_VALUE); // 无法缩小范围时，保留整个有符号 i32 区间
        static final Span COUNT=new Span(0,Integer.MAX_VALUE); // 已知计数不会为负时，下界可从 0 开始
        static Span of(long lo,long hi) { // 构造区间，超出 i32 可表示范围时退回全域
            return lo<Integer.MIN_VALUE || hi>Integer.MAX_VALUE ? FULL : new Span(lo,hi); // 如果结果可能超出 i32，就不能拿回绕前的界继续推理
        } // of 处理完毕
        static Span get(Map<String,Span> known,String value) { // 查找已知范围，常量直接得到单点区间
            Integer n=constant(value); // 先看这个值本身是不是一个确定的整数
            return n==null ? known.getOrDefault(value,FULL) : new Span(n,n); // 常量的上下界相等，变量查表，查不到就用完整范围
        } // get 处理完毕
        Span union(Span other) { return new Span(Math.min(lo,other.lo),Math.max(hi,other.hi)); } // 取覆盖两组可能值的最小闭区间
        long magnitude() { return Math.max(Math.abs(lo),Math.abs(hi)); } // 返回两个端点中更大的绝对值
        Span product(Span v) { // 根据四个端点乘积保守估计乘法范围
            long a=lo*v.lo, b=hi*v.lo, c=lo*v.hi, d=hi*v.hi; // 两个区间可能跨过 0，求乘积时要考虑四种端点组合
            return of(Math.min(Math.min(a,b),Math.min(c,d)),Math.max(Math.max(a,b),Math.max(c,d))); // 用四个乘积里最小和最大的两个值确定新范围
        } // product 处理完毕
        static Span infer(Map<String,Span> known,String rhs) { // 推导算术、phi、select 和零扩展的区间
            Matcher op=BINARY.matcher(rhs); // 按整数二元运算的格式匹配，提取运算符和左右两项
            if (op.matches()) { // 匹配到整数二元运算时进入这个分支
                Span a=get(known,op.group(2)), b=get(known,op.group(3)); // 分别查出左右操作数能取到的范围
                return switch(op.group(1)) { // 根据运算符选择计算新上下界的方法
                    case "add" -> of(a.lo+b.lo,a.hi+b.hi); // 最小和来自两个下界，最大和来自两个上界
                    case "sub" -> of(a.lo-b.hi,a.hi-b.lo); // 最小差用左下界减右上界，最大差反过来
                    case "mul" -> a.product(b); // 乘法要检查两端点的四种组合
                    case "shl" -> b.lo==b.hi && b.lo>=0 && b.hi<32 // 只有移位量确定且在 0 到 31 之间才继续缩小范围
                            ? of(a.lo<<b.lo,a.hi<<b.lo) : FULL; // 两端都左移同样的位数，不能确定时保留完整范围
                    case "srem" -> b.magnitude()==0 ? FULL : // 除数幅度为零时不利用这个取余来收紧范围
                            new Span(Math.max(Math.min(a.lo,0),1-b.magnitude()), // 余数可能为负，但不会小于负的除数幅度加一
                                     Math.min(Math.max(a.hi,0),b.magnitude()-1)); // 正余数也一定小于除数的绝对值
                    case "sdiv" -> b.lo==b.hi && b.lo>0 ? of(a.lo/b.lo,a.hi/b.lo) // 固定正除数可以直接用两端分别相除
                            : of(-a.magnitude(),a.magnitude()); // 其他情况用被除数的最大绝对值给出保守范围
                    default -> FULL; // 不认识的运算按整个 i32 范围处理
                }; // 结束按不同情况选择处理方式
            } // 上面的情况会直接返回，其余情况继续往下判断
            if (rhs.startsWith("phi i32 ")) { // 这里处理 rhs 以“phi i32”开头的情况
                Span range=null; // 暂时还没有找到取值范围
                Matcher m=INCOMING.matcher(rhs); // 尝试匹配 phi 的值和来源块
                while(m.find()) { // 在这条指令里继续查找 phi 的值和来源块
                    Span x=get(known,m.group(1)); // 从已有记录中查 known 对应的值
                    range=range==null?x:range.union(x); // range 还没确定时取 x，否则取 range.union(x)
                } // 重新检查循环条件，决定是否继续
                return range==null?FULL:range; // range 还没确定时取 FULL，否则取 range
            } // 上面的情况会直接返回，其余情况继续往下判断
            Matcher choice=CHOICE.matcher(rhs); // 尝试匹配整数 select
            if (choice.matches()) return get(known,choice.group(2)).union(get(known,choice.group(3))); // 如果匹配到整数 select，就提前返回
            return EXTEND.matcher(rhs).matches() ? new Span(0,1) : FULL; // 匹配到布尔值到整数的零扩展时取 new Span(0,1)，否则取 FULL
        } // infer 处理完毕
    } // Span 的定义到这里结束

    record Loop(BasicBlock before, BasicBlock head, BasicBlock body, // 记录前置块、循环头、循环体及归纳变量
                        Map<String,String> initial, Map<String,String> next, String index, String limit) { // 记录循环初值、回边值、归纳变量名以及终止边界
        String start() { return initial.get(index); } // 从初值表查找循环起始下标
        List<String> instructions() { return body.lines.subList(0,body.lines.size()-1); } // 取出循环体中除终结指令外的指令
        String condition() { return head.lines.get(head.lines.size()-2).split(" = ",2)[0]; } // 取得循环头用于条件跳转的比较结果名
    } // Loop 的定义到这里结束

    static final String V4 = "<4 x i32>"; // 把 V4 设为 “<4 x i32>”
    static final Pattern VEC_BIT = Pattern.compile("(and|or|lshr) i32 ([^,]+), (.+)"); // 定义正则，后面用来识别向量位运算
    static final Pattern VEC_UNSIGNED = Pattern.compile("icmp (ule|ugt) i32 ([^,]+), (.+)"); // 定义正则，后面用来识别无符号向量运算
    static final Pattern ARRAY_GEP = Pattern.compile("getelementptr (\\[\\d+ x i32\\]), ptr ([^,]+), i32 0, i32 (.+)"); // 定义正则，后面用来识别数组元素寻址
    static final Pattern VECTOR_LOAD = Pattern.compile("load i32, ptr (%\\w+)"); // 定义正则，后面用来识别向量读取
    static final Pattern VECTOR_STORE = Pattern.compile("store i32 ([^,]+), ptr (%\\w+)"); // 定义正则，后面用来识别向量写入
    static final Pattern CHOICE = Pattern.compile("select i1 (%\\w+), i32 ([^,]+), i32 (.+)"); // 定义正则，后面用来识别整数 select
    static final Pattern LOGIC = Pattern.compile("select i1 (%\\w+), i1 ([^,]+), i1 (.+)"); // 定义正则，后面用来识别逻辑运算

    record Winner(String value,String position,String predicate,boolean last,String candidate) { // 记录极值、位置、比较方向与相等时的选择
        boolean includes(String name) { return name.equals(value) || name.equals(position); } // 判断变量是否为所跟踪的值或位置
        String startPosition(Loop l,boolean reverse) { // 按扫描方向和相等规则选择初始位置
            if (!last) return l.initial.get(position); // 如果标记 last 为假，就返回 l.initial[position]
            return Integer.toString(reverse?Integer.MAX_VALUE:Integer.MIN_VALUE); // 把计算结果转成文本返回
        } // startPosition 处理完毕
    } // Winner 的定义到这里结束

    static final Pattern POINTER_CHOICE=Pattern.compile("(%\\w+) = select i1 (%\\w+), ptr ([^,]+), ptr (\\S+)"); // 定义正则，后面用来识别在两个指针间选择的 select
    static boolean reusable(String rhs) { // 判断操作码是否属于可复用的表达式集合
        return rhs.startsWith("add ") || rhs.startsWith("sub ") || rhs.startsWith("mul ") // 加减乘的结果只依赖操作数，可以查找已有计算
                || rhs.startsWith("sdiv ") || rhs.startsWith("srem ") || rhs.startsWith("shl ") // 除余和移位也可以复用，但提前执行还要另做检查
                || rhs.startsWith("icmp ") || rhs.startsWith("zext ") || rhs.startsWith("getelementptr ") // 比较、扩展和地址计算都不会直接改动内存
                || rhs.startsWith("sext ") || rhs.startsWith("trunc ") || rhs.startsWith("ashr ") // 符号扩展、截断和算术右移也允许复用
                || rhs.startsWith("lshr ") || rhs.startsWith("and ") || rhs.startsWith("xor ") // 还允许逻辑右移、按位与和异或
                || rhs.startsWith("select "); // select 可以复用。普通 load 和一般函数调用需要额外分析
    } // reusable 处理完毕

} // IR 的定义到这里结束
