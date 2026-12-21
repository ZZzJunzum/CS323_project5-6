package impl; // 和其他优化类放在同一个包，方便共享类和方法

import java.util.*; // 引入存指令、查名字和去重用的集合
import java.util.regex.*; // 用正则从 IR 文本中提取操作数和标签
import static impl.IR.*; // 直接使用 IR 里的类型、指令匹配规则和图操作


final class Vectorizer { // 一次计算四个整数，先检查地址和数据依赖，不安全时保留逐项执行
    private final Optimizer ir; // 保存共享的优化器，生成临时名和调用其他优化时用它
    Vectorizer(Optimizer ir) { this.ir = ir; } // 保存优化器上下文，复用分析和指令生成器

    private record Distance(long amount, String variable, boolean subtract) {} // 用常量和可选变量表示偏移差
    private record Access(String base, Distance offset) {} // 把一次访问表示成基址和相对偏移

    String splat(List<String> lines, String value) { // 将单个 i32 值复制到四个通道
        if (constant(value)!=null) // 如果 value 的整数值已经有值，就提前返回
            return "<i32 " + String.join(", i32 ",Collections.nCopies(4,value)) + ">"; // 把同一个整数填进四个位置，让四路计算都能用它
        String first = ir.emit(lines,"insertelement " + V4 + " poison, i32 " + value + ", i32 0"); // 把标量放入向量的指定位置
        return ir.emit(lines,"shufflevector " + V4 + " " + first + ", " + V4 + " poison, <4 x i32> zeroinitializer"); // 重排向量各路，准备配对计算，返回结果名
    } // splat 处理完毕

    private String extremum(Loop loop, String name, String rhs) { // 识别由比较与选择组成的极值更新
        Matcher choice=CHOICE.matcher(rhs); // 尝试匹配整数 select
        if (!choice.matches()) return null; // 如果没有匹配到整数 select，就返回 null
        String cmp=choice.group(1), yes=choice.group(2), no=choice.group(3); // 从匹配结果中分别取出选择条件、真时的值、假时的值
        if (yes.equals(no) || !(yes.equals(name) || no.equals(name))) return null; // 出现“yes 与 no 相同”等情况之一就不再尝试，返回 null
        String predicate=null; // 暂时还没有找到比较方式
        int uses=0; // 把 uses 设为 0
        for (String line:loop.instructions()) { // 按原顺序检查循环体里的每条计算指令
            Matcher tokens=REGISTER.matcher(line); // 准备找出这段文字里所有以 % 开头的名字
            while (tokens.find()) if (tokens.group().equals(cmp)) uses++; // 在这条指令里继续查找寄存器名
            if (!line.startsWith(cmp+" = ")) continue; // 跳过无关指令，只找定义比较结果的那一行
            Matcher op=COMPARE.matcher(line.substring(line.indexOf(" = ")+3)); // 尝试提取比较方式和左右两个操作数
            if (!op.matches() || !op.group(1).startsWith("s")) return null; // 如果没有匹配到整数比较或 op.group(1) 不以“s”开头，就返回 null
            boolean smaller=op.group(1).startsWith("sl"); // 看比较符是否为小于或小于等于，后面再结合两项的位置判断
            if (op.group(2).equals(no) && op.group(3).equals(yes)) smaller=!smaller; // 若左操作数与 no 相同且右操作数与 yes 相同，就判断标记 smaller 为假
            else if (!op.group(2).equals(yes) || !op.group(3).equals(no)) return null; // 如果左操作数与 yes 不同或右操作数与 no 不同，就返回 null
            predicate=smaller?"slt":"sgt"; // 标记 smaller 为真时取 “slt”，否则取 “sgt”
        } // 对 line 的处理结束，继续看下一项
        return uses==2 ? predicate : null; // 把 predicate 作为当前的结果，条件不符就留空
    } // extremum 处理完毕

    Winner indexedExtremum(Loop l,boolean reverse) { // 找出同时维护极值与位置的循环
        if (l.initial().size()!=3 || l.initial().containsValue("undef")) return null; // 如果循环初值的数量不等于 3 或 containsValue 返回真，就返回 null
        Map<String,String> defs=new LinkedHashMap<>(); // 建表记录每个名字对应的定义
        Map<String,Integer> uses=new LinkedHashMap<>(); // 建表记录每个结果被使用的次数
        for (String line:l.instructions()) { // 按原顺序检查循环体里的每条计算指令
            int eq=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            String rhs=eq<0?line:line.substring(eq+3); // 按“这行没有定义新值”的判断结果选择等号右侧的表达式的取值
            if (eq>=0) defs.put(line.substring(0,eq),rhs); // 若这行定义了新值，就按结果名记住生成它的指令，方便稍后反查
            Matcher m=REGISTER.matcher(rhs); // 准备找出这段文字里所有以 % 开头的名字
            while (m.find()) uses.merge(m.group(),1,Integer::sum); // 在这条指令里继续查找寄存器名
        } // 对 line 的处理结束，继续看下一项
        String value=null, position=null; // 分别找出保存极值和保存它所在下标的变量
        for (String name:l.initial().keySet()) if (!name.equals(l.index())) { // 逐个检查循环头里需要从上一轮传过来的值
            if (uses.containsKey(l.next().get(name))) return null; // 如果 uses 中有 name 的回边值，就返回 null
            if (uses.getOrDefault(name,0)==2) value=name; // 检查结果是否还有其他用途，符合条件时把 value 改为 name
            if (uses.getOrDefault(name,0)==1) position=name; // 检查结果是否还有其他用途，符合条件时把 position 改为 name
        } // 这个分支到这里结束
        if (value==null || position==null) return null; // 如果 value 还没确定或 position 还没确定时，返回 null
        Matcher a=CHOICE.matcher(defs.getOrDefault(l.next().get(value),"")); // 尝试匹配整数 select
        Matcher b=CHOICE.matcher(defs.getOrDefault(l.next().get(position),"")); // 尝试匹配整数 select
        if (!a.matches() || !b.matches() || !a.group(1).equals(b.group(1)) || uses.get(a.group(1))!=2) return null; // 检查整数 select 的格式和操作数，有一项不合要求就返回 null
        boolean chooseTrue=a.group(3).equals(value); // 记下假时的值和 value 是否相同
        String candidate=a.group(chooseTrue?2:3); // 从匹配结果中取出 a 匹配的内容
        if (!a.group(chooseTrue?3:2).equals(value) || !b.group(chooseTrue?3:2).equals(position) // 检查表达式与循环下标的关系
                || !b.group(chooseTrue?2:3).equals(l.index())) return null; // 没有找到合适的结果，交给调用者尝试其他办法
        Matcher cmp=COMPARE.matcher(defs.getOrDefault(a.group(1),"")); // 尝试提取比较方式和左右两个操作数
        if (!cmp.matches() || !cmp.group(1).startsWith("s")) return null; // 如果没有匹配到整数比较或 cmp.group(1) 不以“s”开头，就返回 null
        boolean left=cmp.group(2).equals(candidate); // 记下左操作数和 candidate 是否相同
        if (!cmp.group(left?2:3).equals(candidate) || !cmp.group(left?3:2).equals(value)) return null; // 检查匹配到的操作数是否符合要求，有一项不合要求就返回 null
        boolean smaller=cmp.group(1).startsWith("sl") ^ !left ^ !chooseTrue; // 结合候选在哪边、条件成立时选谁，判断是不是在找最小值
        boolean last=cmp.group(1).endsWith("e")==chooseTrue; // 相等时也会换成新候选，就保留最后一次出现的下标
        Integer start=constant(l.start()); // 尝试读出循环起点，不能确定为整数时得到 null
        if (last && start!=null && start==(reverse?Integer.MAX_VALUE:Integer.MIN_VALUE)) return null; // 检查结果是否会超出整数范围，满足条件时不再尝试，返回 null
        return new Winner(value,position,smaller?"slt":"sgt",last,candidate); // 把各项信息合成 Winner 返回
    } // indexedExtremum 处理完毕

    private void joinWinners(List<String> out,Winner w,boolean reverse,Map<String,String> a,Map<String,String> b) { // 合并两组候选，按方向与平局规则选位置
        String left=a.get(w.value()), right=b.get(w.value()), lp=a.get(w.position()), rp=b.get(w.position()); // 分别取两组候选的值和下标，后面成对选择
        String better=ir.emit(out,"icmp "+w.predicate()+" "+V4+" "+left+", "+right); // 按原来的比较方式生成每一路的条件
        String same=ir.emit(out,"icmp eq "+V4+" "+left+", "+right); // 逐路检查两边是否相等
        String first=ir.emit(out,"icmp "+(reverse!=w.last()?"sgt":"slt")+" "+V4+" "+lp+", "+rp); // 按原来的比较方式生成每一路的条件
        String tie=ir.emit(out,"and <4 x i1> "+same+", "+first); // 逐路按位与留下两边共同为 1 的位，结果记作 tie
        String take=ir.emit(out,"or <4 x i1> "+better+", "+tie); // 逐路用按位或合并位标记，结果记作 take
        a.put(w.value(),ir.emit(out,"select <4 x i1> "+take+", "+V4+" "+left+", "+V4+" "+right)); // 把对应关系存进 a，稍后按键查找
        a.put(w.position(),ir.emit(out,"select <4 x i1> "+take+", "+V4+" "+lp+", "+V4+" "+rp)); // 把对应关系存进 a，稍后按键查找
    } // joinWinners 处理完毕

    private void combineWinner(List<String> out,Loop l,Winner w,boolean reverse, // 按比较条件合并获胜值及位置
                               Map<String,String> sums,Map<String,String> tail) { // sums 记录各路累积值，tail 留给剩余几轮接着用
        for (String shuffle:List.of("<i32 2, i32 3, i32 0, i32 1>","<i32 1, i32 0, i32 3, i32 2>")) { // 逐个处理这几个候选项
            Map<String,String> pair=new LinkedHashMap<>(); // 建表记录配对关系
            for (String name:List.of(w.value(),w.position())) // 逐个处理这几个候选项
                pair.put(name,ir.emit(out,"shufflevector "+V4+" "+sums.get(name)+", "+V4+" poison, "+V4+" "+shuffle)); // 记下配对关系，按 name 查找
            joinWinners(out,w,reverse,sums,pair); // 合并两组候选，按方向与平局规则选位置
        } // 对 shuffle 的处理结束，继续看下一项
        String value=ir.emit(out,"extractelement "+V4+" "+sums.get(w.value())+", i32 0"); // 取出向量中的一个元素作为标量
        String position=ir.emit(out,"extractelement "+V4+" "+sums.get(w.position())+", i32 0"); // 取出向量中的一个元素作为标量
        if (w.last()) { // 这里处理 last 返回真的情况
            String none=ir.emit(out,"icmp eq i32 "+position+", "+w.startPosition(l,reverse)); // 检查两边是否相等
            position=ir.emit(out,"select i1 "+none+", i32 "+l.initial().get(w.position())+", i32 "+position); // 用 select 根据条件取值，结果记作 position
        } // 这个分支到这里结束
        tail.put(w.value(),value); // 记下收尾时使用的值，按 w 的值查找
        tail.put(w.position(),position); // 记下收尾时使用的值，按 w 的位置查找
    } // combineWinner 处理完毕

    final class VectorPack { // 将一个循环体翻译为四通道操作
        final Loop loop; // 保存正在尝试改写的循环
        final List<String> instructions; // 保存要分成四路执行的循环体指令
        final Map<String,Access> addresses = new LinkedHashMap<>(); // 建表记录地址及其来源
        final Set<String> stores = new LinkedHashSet<>(); // 用集合记录写内存的指令
        private record MemoryOp(Access at,boolean write) {} // 记录一次向量内存操作所需的访问信息
        final List<MemoryOp> sequence=new ArrayList<>(); // 准备存放各次操作的原始顺序
        final Map<String,String> broadcasts = new LinkedHashMap<>(); // 建表记录已经广播到各路的值
        final Map<String,String> inverseDivisors=new LinkedHashMap<>(); // 建表记录各除数的倒数参数
        final Map<String,String> laneQuotients=new LinkedHashMap<>(); // 建表记录各路已经计算的商
        final Map<String,Span> spans = new LinkedHashMap<>(); // 建表记录已知的数值范围
        final Set<String> local = new HashSet<>(); // 用 local 收集不重复的项
        final Map<String,Distance> offsets = new LinkedHashMap<>(); // 建表记录相对起点的偏移
        final Map<Distance,String> displacements=new LinkedHashMap<>(); // 建表记录算过的地址偏移
        final Map<Access,String> pointers=new LinkedHashMap<>(); // 建表记录可复用的指针
        final Set<String> guards=new LinkedHashSet<>(); // 用集合记录需要的保护条件
        boolean reverse, allowGuards; // 分别表示是否倒序访问、是否允许加运行时检查
        final List<String> setup = new ArrayList<>(), lines = new ArrayList<>(); // 分别记录进入循环前要做的准备、指令文本
        final Map<String,String> values = new LinkedHashMap<>(); // 建表记录当前可用的值
        Map<String,String> prepared=Map.of(); // 建立这次改写用的对照表
        String origin, vectorOrigin; // 分开保存本组的起始下标和四个下标组成的向量
        int position; // 记录当前这四项相对整组起点的偏移

        VectorPack(Loop loop) { // 收集局部值与指令，准备除余等改写
            this.loop = loop; // 把传入的 loop 保存在当前对象中
            BasicBlock plan=new BasicBlock(loop.body().name); // 新建保存 plan 路径指令的基本块
            plan.lines.addAll(loop.instructions()); // 把循环体内的指令接到 plan 块
            if (plan.lines.stream().anyMatch(s->s.contains(" = srem i32 "))) ir.math.remainderTests(List.of(plan)); // 检查是否包含需要检查的内容，符合条件时识别只用于比较的余数并简化判断
            instructions=plan.lines; // 取出 plan 中待处理的指令列表
            local.addAll(loop.initial().keySet()); // 将选中的内容一起加入 local
            local.add(loop.condition()); // 把 loop 的循环条件加入 local
            offsets.put(loop.index(),new Distance(0,null,false)); // 记下相对起点的偏移，按循环下标查找
            Integer first=constant(loop.start()), last=constant(loop.limit()); // 分别尝试把这几个操作数解析成常量，不能确定时保留 null
            if (first!=null && last!=null && last!=Integer.MIN_VALUE && last!=Integer.MAX_VALUE) // 检查结果是否会超出整数范围
                spans.put(loop.index(),new Span(Math.min(first,last),Math.max(first,last))); // 记下循环下标的取值范围，供后续判断使用
            for (String line : instructions) { // 从 instructions 中逐个取出 line
                int at=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
                if (at<0) continue; // 没有等号就没有新的定义，继续看下一条
                String name=line.substring(0,at); // 取等号左侧定义的结果名
                local.add(name); // 把 name 加入 local
                Span stored=ir.privateLoads.get(name); // 查询 name 已经推算出的上下界
                spans.put(name,stored!=null?stored:Span.infer(spans,line.substring(at+3))); // 记下 name 的取值范围，供后续判断使用
                Matcher op=BINARY.matcher(line.substring(at+3)); // 按整数二元运算的格式匹配，提取运算符和左右两项
                if (!op.matches()) continue; // 如果没有匹配到整数二元运算，就跳过这一项
                Integer step=constant(op.group(3)); // 检查右操作数能否直接读成整数常量
                if (op.group(2).equals(loop.index()) && (op.group(1).equals("add") || op.group(1).equals("sub"))) { // 这里处理左操作数与循环下标相同且操作是 add 或操作是 sub 的情况
                    boolean sub=op.group(1).equals("sub"); // 记下这一步是不是减法，后面计算偏移时要用到正负号
                    if (step!=null) offsets.put(name,new Distance(sub?-step.longValue():step.longValue(),null,false)); // 若 step 已经有值，就记下相对起点的偏移，按 name 查找
                    else if (op.group(3).startsWith("%") && !local.contains(op.group(3))) // 这里处理 op.group(3) 是局部名字且 local 中没有右操作数的情况
                        offsets.put(name,new Distance(0,op.group(3),sub)); // 记下相对起点的偏移，按 name 查找
                } // 这个分支到这里结束
            } // 对 line 的处理结束，继续看下一项
        } // 构造完成，后面可以使用这个对象

        String vector(String operand) { // 取得已有向量值，或广播循环不变量
            if (values.containsKey(operand)) return values.get(operand); // 如果 values 中有 operand，就返回 values[operand]
            if (operand.equals(loop.index())) { // 这里处理 operand 与循环下标相同的情况
                if (vectorOrigin==null) vectorOrigin=splat(lines,origin); // 若 vectorOrigin 还没确定时，将单个 i32 值复制到四个通道
                String v=ir.emit(lines,"add "+V4+" "+vectorOrigin+", <i32 "+position+ // 逐路把两项加起来，结果记作 v
                        ", i32 "+(position+1)+", i32 "+(position+2)+", i32 "+(position+3)+">"); // 再填入后面三个连续下标，让四路各算一项
                values.put(operand,v); // 把 operand 对应的值更新为 v
                return v; // 返回 v，供调用者继续使用
            } // 上面的情况会直接返回，其余情况继续往下判断
            if (local.contains(operand) || operand.equals("undef")) return null; // 如果 local 中有 operand 或 operand 与 “undef” 相同，就返回 null
            return broadcasts.computeIfAbsent(operand,k->splat(setup,k)); // 同一个标量只复制成四路一次，后面直接查表复用
        } // vector 处理完毕

        String offset(Distance d) { // 从下标表达式分离常量与变量偏移
            return displacements.computeIfAbsent(d,key->{ // 同一个偏移只计算一次，第一次用到时才生成指令
                if (key.variable==null) return Long.toString(key.amount); // key.variable 还没确定时，提前返回
                String wide=ir.emit(setup,"sext i32 "+key.variable+" to i64"); // 保留符号扩宽整数，给中间计算留出空间
                return key.subtract?ir.emit(setup,"sub i64 0, "+wide):wide; // 根据条件决定是否取 wide 的相反数
            }); // 这个条目的处理结束
        } // offset 处理完毕

        boolean checkOffsets(boolean inclusive) { // 对比访问间距，筛查跨迭代的内存冲突
            for (Distance d:new LinkedHashSet<>(displacements.keySet())) { // 沿给定顺序依次检查 d 对应的内容
                if (d.variable==null && d.amount==0) continue; // 如果 d.variable 还没确定且 d.amount 为零，就跳过这一项
                if (inclusive) { // 这里处理比较条件包括等号的情况
                    int edge=reverse?Integer.MIN_VALUE:Integer.MAX_VALUE; // 按倒序处理时取整数下限，否则取整数上限
                    Integer limit=constant(loop.limit()); // 检查 loop 的上界能否直接读成整数常量
                    if (limit==null) guards.add(ir.emit(setup,"icmp ne i32 "+loop.limit()+", "+edge)); // 若 limit 还没确定时，检查两边是否不同
                    else if (limit==edge) return false; // 如果 limit 等于 edge，就返回假
                } // 对 inclusive 成立时的处理到这里结束
                for (boolean lower:List.of(true,false)) { // 逐个处理这几个候选项
                    if (d.variable==null && (lower?d.amount>=0:d.amount<=0)) continue; // 检查所需信息是否齐全，满足条件时跳到下一轮
                    boolean limit=lower==reverse; // 判断 lower 等于 reverse
                    String endpoint=limit?loop.limit():loop.start(); // 标记 limit 为真时取 loop 的上界，否则取 loop 的起点
                    long delta=limit && !inclusive?(lower?1:-1):0; // 标记 limit 为真且比较条件不含等号时取 lower?1:-1，否则取 0
                    Integer known=constant(endpoint); // 检查 endpoint 能否直接读成整数常量
                    long extreme=lower?Integer.MIN_VALUE:Integer.MAX_VALUE; // 标记 lower 为真时取整数下限，否则取整数上限
                    if (d.variable==null) { // 这里处理 d.variable 还没确定的情况
                        long value=(known==null?extreme:known.longValue())+delta+d.amount; // 根据前面的值计算当前值
                        if (lower?value>=extreme:value<=extreme) continue; // 即使取到这个端点也不越界，就省掉这次运行时检查
                        if (known!=null) return false; // 如果 known 已经有值，就返回假
                    } // 这个分支到这里结束
                    String bound=ir.emit(setup,"sext i32 "+endpoint+" to i64"); // 保留符号，把 endpoint 从 i32 转为 i64
                    String sum=ir.emit(setup,"add i64 "+bound+", "+offset(d)); // 把两项加起来，结果记作 sum
                    guards.add(ir.emit(setup,"icmp "+(lower?"sge":"sle")+" i64 "+sum+", "+(extreme-delta))); // 按原来的比较方式生成新的判断结果
                } // 对 lower 的处理结束，继续看下一项
            } // 对 d 的处理结束，继续看下一项
            return true; // 返回真，表示这个条件成立
        } // checkOffsets 处理完毕

        String address(Access a) { // 构造当前组首元素的指针
            return pointers.computeIfAbsent(a,key->{ // 地址第一次用到时再计算，后续比较复用它的整数表示
                String start=ir.emit(setup,"getelementptr i32, ptr "+key.base+", i64 "+offset(key.offset)); // 按元素类型和下标算地址，暂时不读写内存
                return ir.emit(setup,"ptrtoint ptr "+start+" to i64"); // 把指针 start 转成 i64，返回结果名
            }); // 这个条目的处理结束
        } // address 处理完毕

        boolean legalMemory(MemoryFlow memory) { // 检查把四轮改成一起读写后，后面的读取会不会错过前面的更新
            for (int i=0;i<sequence.size();i++) for (int j=0;j<i;j++) { // 每次访问都和排在它之前的访问配成一对，逐对核对执行顺序
                MemoryOp a=sequence.get(j), b=sequence.get(i); // a 是先出现的读写，b 是后出现的读写
                if (!(a.write || b.write) || !a.at.base.equals(b.at.base) // 两次都只是读就不会互相覆盖，基址不同的情况放到后面再判断
                        || a.at.offset.variable!=null || b.at.offset.variable!=null) continue; // 偏移含变量时无法直接算间距，留给后面的地址检查
                long gap=(reverse?-1:1)*(b.at.offset.amount-a.at.offset.amount); // 按循环前进的方向计算两个访问相隔几个元素
                if (gap>0 && gap<4) return false; // 相隔一到三个元素时，四路并行可能改变读写先后，保留逐项执行
            } // 本轮处理完，更新 j 再检查循环条件
            Set<Access> unique=new LinkedHashSet<>(addresses.values()); // 同一地址只需检查一次，先去掉重复的地址记录
            for (String dest:stores) { // 只从会写入的地址出发，因为纯读取之间没有覆盖问题
                Access w=addresses.get(dest); // 取出这次写入从哪个数组开始、偏移多少
                for (Access a:unique) { // 把这个写入地址和循环访问的各个地址逐一比较
                    if (w.equals(a)) continue; // 同一位置的处理顺序没有变化，这里可以跳过
                    if (w.base.equals(a.base) && w.offset.variable==null && a.offset.variable==null) continue; // 基址相同且偏移都固定的情况，前面已按读写顺序查过
                    if (!memory.root(w.base).equals(memory.root(a.base)) && memory.separate(w.base,a.base)) continue; // 已经证明两块内存分开，就不用再比较地址
                    String diff=ir.emit(setup,"sub i64 "+address(w)+", "+address(a)); // 两个位置都转成整数地址，相减得到相隔的字节数
                    String biased=ir.emit(setup,"add i64 "+diff+", 15"); // 差值加 15 后，原来相隔不到 16 字节的情况落在 0 到 30
                    String apart=ir.emit(setup,"icmp uge i64 "+biased+", 31"); // 按无符号数判断是否至少相隔 16 字节，正好是四个 i32 的宽度
                    String equal=ir.emit(setup,"icmp eq i64 "+diff+", 0"); // 两个起始地址完全相同是另一种允许的情况
                    guards.add(ir.emit(setup,"or i1 "+apart+", "+equal)); // 地址完全相同或相隔至少一组才允许并行，否则走原来的路径
                } // 对 a 的处理结束，继续看下一项
            } // 对 dest 的处理结束，继续看下一项
            return guards.size()<=12; // 需要的运行时检查超过 12 个就放弃，避免检查本身太耗时
        } // legalMemory 处理完毕

        String varyingDivision(String x,String y,boolean rem,Span numerator) { // 根据分子范围选择通道除法并复用商
            String a=vector(x), b=vector(y); // 把两个操作数都换成四路的值
            if (a==null || b==null) return null; // 如果 a 还没确定或 b 还没确定时，返回 null
            boolean small=numerator.magnitude()<=(1<<20); // 判断 numerator 的最大绝对值不超过 1<<20
            String ty=small?"<4 x float>":"<4 x double>"; // 根据条件在 “<4 x float>” 和 “<4 x double>” 中选一个
            String pair=ty+" "+a+","+b; // 把各部分拼成 pair 所需的文本
            String whole=laneQuotients.get(pair); // 查找各路已经计算的商，用 pair 定位
            if (whole==null) { // 这里处理 whole 还没确定的情况
                whole=vectorQuotient(a,b,y,ty,small); // 发出向量除法或使用预先计算的倒数
                laneQuotients.put(pair,whole); // 记下各路已经计算的商，按 pair 查找
            } // 这个分支到这里结束
            if (!rem) return whole; // 如果标记 rem 为假，就返回 whole
            String product=ir.emit(lines,"mul "+V4+" "+whole+", "+b); // 逐路把两项相乘，结果记作 product
            return ir.emit(lines,"sub "+V4+" "+a+", "+product); // 逐路用左边的值减去右边的值，返回结果名
        } // varyingDivision 处理完毕

        private String vectorQuotient(String a,String b,String y,String ty,boolean small) { // 发出向量除法或使用预先计算的倒数
            String u=ir.emit(lines,"sitofp "+V4+" "+a+" to "+ty); // 把有符号整数转成浮点数
            String q; // 留出存放浮点商的位置，最后再转回整数
            if (!local.contains(y) && !prepared.containsKey(y) && y.startsWith("%")) { // 这里处理 local 中没有 y 且 prepared 中没有 y 且 y 是局部名字的情况
                String inv=inverseDivisors.computeIfAbsent(ty+y,k->{ // 查已有记录，还没有才创建并缓存，避免重复生成
                    String c=ir.math.adjustedReciprocal(setup,y,small); // 保护除数并生成经过修正的浮点倒数
                    String lane=ir.emit(setup,"insertelement "+ty+" poison, "+(small?"float ":"double ")+c+", i32 0"); // 把标量放入向量的指定位置
                    return ir.emit(setup,"shufflevector "+ty+" "+lane+", "+ty+" poison, "+V4+" zeroinitializer"); // 重排向量各路，准备配对计算，返回结果名
                }); // 这个条目的处理结束
                q=ir.emit(lines,"fmul "+ty+" "+u+", "+inv); // 把浮点数乘以先前准备的系数
            } else { // 不能共用一个倒数时，四路各自做浮点除法
                String v=ir.emit(lines,"sitofp "+V4+" "+b+" to "+ty); // 把有符号整数转成浮点数
                q=ir.emit(lines,"fdiv "+ty+" "+u+", "+v); // 计算浮点除法
            } // 这个分支到这里结束
            return ir.emit(lines,"fptosi "+ty+" "+q+" to "+V4); // 把浮点值转换为有符号整数，返回结果名
        } // vectorQuotient 处理完毕

        String division(String x, int divisor, boolean rem, boolean nonnegative,Span span) { // 区分常量、循环不变与逐通道变化的除数
            if (rem && divisor<0) divisor=-divisor; // 若标记 rem 为真且 divisor 小于 0，就把除数设为 -divisor
            if (x==null || divisor<=0) return null; // 如果 x 还没确定或 divisor 不超过 0，就返回 null
            if (span.magnitude()<divisor) return rem?x:"zeroinitializer"; // 如果 span 的最大绝对值小于 divisor，就提前返回
            if (span.lo()>=0) nonnegative=true; // 若 span 的下界至少为 0，就把 nonnegative 标为真
            if (divisor==1) return rem?"zeroinitializer":x; // 如果 divisor 等于 1，就提前返回
            String quotient; // 先算四路的商，需要余数时再用它还原
            if (rem && span.magnitude()<2L*divisor && (!nonnegative || (divisor & (divisor-1))!=0)) { // 检查数据的最大绝对值
                String d=vector(Integer.toString(divisor)), r=x; // 把除数复制四份，余数暂时从原数开始修正
                if (!nonnegative && span.lo()<=-divisor) { // 这里处理标记 nonnegative 为假且 span 的下界不超过 -divisor 的情况
                    String low=ir.emit(lines,"icmp slt "+V4+" "+x+", "+vector(Integer.toString(1-divisor))); // 逐路判断左边是否小于右边
                    String mask=ir.emit(lines,"sext <4 x i1> "+low+" to "+V4); // 把四个判断结果分别变成掩码，真变成全 1，假变成 0
                    String correction=ir.emit(lines,"and "+V4+" "+mask+", "+d); // 逐路按位与留下两边共同为 1 的位，结果记作 correction
                    r=ir.emit(lines,"add "+V4+" "+r+", "+correction); // 逐路把两项加起来，结果记作 r
                } // 这个分支到这里结束
                if (span.hi()>=divisor) { // 这里处理 span 的上界至少为 divisor 的情况
                    String high=ir.emit(lines,"icmp sgt "+V4+" "+x+", "+vector(Integer.toString(divisor-1))); // 逐路判断左边是否大于右边
                    String mask=ir.emit(lines,"sext <4 x i1> "+high+" to "+V4); // 把四个判断结果分别变成掩码，真变成全 1，假变成 0
                    String correction=ir.emit(lines,"and "+V4+" "+mask+", "+d); // 逐路按位与留下两边共同为 1 的位，结果记作 correction
                    r=ir.emit(lines,"sub "+V4+" "+r+", "+correction); // 逐路用左边的值减去右边的值，结果记作 r
                } // 这个分支到这里结束
                return r; // 返回 r，供调用者继续使用
            } // 上面的情况会直接返回，其余情况继续往下判断
            if ((divisor & (divisor-1))==0) { // 检查除数及取值范围
                String shift=vector(Integer.toString(Integer.numberOfTrailingZeros(divisor))); // 取得已有向量值，或广播循环不变量
                String mask=vector(Integer.toString(divisor-1)); // 取得已有向量值，或广播循环不变量
                if (nonnegative) // 如果标记 nonnegative 为真，就提前返回
                    return ir.emit(lines,(rem?"and ":"lshr ")+V4+" "+x+", "+(rem?mask:shift)); // 逐路按位与留下两边共同为 1 的位，返回结果名
                String sign=ir.emit(lines,"ashr "+V4+" "+x+", "+vector("31")); // 逐路算术右移，高位保留原符号，结果记作 sign
                String bias=ir.emit(lines,"and "+V4+" "+sign+", "+mask); // 逐路按位与留下两边共同为 1 的位，结果记作 bias
                String biased=ir.emit(lines,"add "+V4+" "+x+", "+bias); // 逐路把两项加起来，结果记作 biased
                if (rem) { // 这里处理标记 rem 为真的情况
                    String residue=ir.emit(lines,"and "+V4+" "+biased+", "+mask); // 逐路按位与留下两边共同为 1 的位，结果记作 residue
                    return ir.emit(lines,"sub "+V4+" "+residue+", "+bias); // 逐路用左边的值减去右边的值，返回结果名
                } // 上面的情况会直接返回，其余情况继续往下判断
                return ir.emit(lines,"ashr "+V4+" "+biased+", "+shift); // 逐路算术右移，高位保留原符号，返回结果名
            } // 上面的情况会直接返回，其余情况继续往下判断
            boolean small=span.magnitude()<=(1<<20); // 判断 span 的最大绝对值不超过 1<<20
            String scalar=small?"float":"double", type="<4 x "+scalar+">"; // 按精度选 float 或 double，并拼出对应的四路类型
            double adjusted=small?(double)Math.nextUp(1.0f/divisor):Math.nextUp(1.0/divisor); // 按“标记 small 为真”的判断结果选择 adjusted 的取值
            long bits=Double.doubleToRawLongBits(adjusted); // 取出调整后倒数的原始位，供 IR 精确写出这个常量
            String k=scalar+" 0x"+Long.toHexString(bits); // 把各部分拼成 k 所需的文本
            String reciprocal="<"+String.join(", ",Collections.nCopies(4,k))+">"; // 按 IR 格式连接各项，拼出完整文本
            String wide=ir.emit(lines,"sitofp "+V4+" "+x+" to "+type); // 把有符号整数转成浮点数
            String scaled=ir.emit(lines,"fmul "+type+" "+wide+", "+reciprocal); // 把浮点数乘以先前准备的系数
            quotient=ir.emit(lines,"fptosi "+type+" "+scaled+" to "+V4); // 把浮点值转换为有符号整数
            if (!rem) return quotient; // 如果标记 rem 为假，就返回 quotient
            String prod=constantProduct(quotient,divisor); // 将适合的常量乘积拆成移位和加减
            return ir.emit(lines,"sub "+V4+" "+x+", "+prod); // 逐路用左边的值减去右边的值，返回结果名
        } // division 处理完毕

        String prefixState, prefixRule; // 记录每一步都有人用的累积结果，以及它的更新方式

        void boundPrefix() { // 推导前缀极值计算中的取值界
            if (prefixState==null || !(prefixRule.equals("sgt") || prefixRule.equals("slt"))) return; // 检查所需信息是否齐全，有一项不合要求就提前返回
            boolean maximum=prefixRule.equals("sgt"), active=false, benefit=false; // 记录是否取最大值、是否已经更新、缩小范围能否帮到除余
            String update=loop.next().get(prefixState), seed=loop.initial().get(prefixState); // 取出每轮更新后的名字，以及第一次进入时的值
            Map<String,Span> candidate=new LinkedHashMap<>(spans); // 复制已知的数值范围，后面的修改只影响这份副本
            int bound=1<<18; // 把 1 左移 18 位
            for (String line:instructions) { // 从 instructions 中逐个取出 line
                int eq=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
                if (eq<0) continue; // 没有等号就没有新的定义，继续看下一条
                String name=line.substring(0,eq), rhs=line.substring(eq+3); // 拆开结果名和计算式，找到极值发生更新的位置
                if (name.equals(update)) { // 这里处理 name 与 update 相同的情况
                    Matcher choice=CHOICE.matcher(rhs); // 尝试匹配整数 select
                    if (!choice.matches()) return; // 如果没有匹配到整数 select，就提前返回
                    String value=choice.group(choice.group(2).equals(prefixState)?3:2); // 从匹配结果中取出 choice 匹配的内容
                    Span term=Span.get(spans,value); // 查询 spans 的范围，常量本身就是上下界
                    if (term.magnitude()>bound) return; // 如果 term 的最大绝对值大于 bound，就提前返回
                    candidate.put(name,maximum?new Span(term.lo(),bound):new Span(-bound,term.hi())); // 记下待验证的候选项，按 name 查找
                    active=true; // 把 active 标为真
                } else if (active) { // 这里处理当前路径有效的情况
                    Matcher op=BINARY.matcher(rhs); // 按整数二元运算的格式匹配，提取运算符和左右两项
                    if (op.matches() && (op.group(1).equals("srem") || op.group(1).equals("sdiv")) // 检查整数二元运算的格式和操作数
                            && Span.get(spans,op.group(2)).magnitude()>(1<<20) // 先看原范围是否超过较低精度算法使用的界限
                            && Span.get(candidate,op.group(2)).magnitude()<=(1<<20)) benefit=true; // 把 benefit 标为真
                    if (!ir.privateLoads.containsKey(name)) candidate.put(name,Span.infer(candidate,rhs)); // 若 ir.privateLoads 中没有 name，就记下待验证的候选项，按 name 查找
                } // 对 active 成立时的处理到这里结束
            } // 对 line 的处理结束，继续看下一项
            if (!benefit) return; // 如果标记 benefit 为假，就提前返回
            Integer initial=constant(seed); // 检查 seed 能否直接读成整数常量
            if (initial==null) guards.add(ir.emit(setup,"icmp "+(maximum?"sle":"sge") // initial 还没确定时，按原来的比较方式生成新的判断结果
                    +" i32 "+seed+", "+(maximum?bound:-bound))); // 限制初值，取最大值时检查上界，取最小值时检查下界
            else if (maximum?initial>bound:initial< -bound) return; // 检查边界是否足够明确，满足条件时提前返回
            spans.putAll(candidate); // 把 candidate 合并进 spans
        } // boundPrefix 处理完毕

        private String combinePrefix(String op,String a,String b) { // 合并两个向量的加减或极值结果
            if (op.equals("add") || op.equals("sub")) return ir.emit(lines,op+" "+V4+" "+a+", "+b); // 如果操作是 add 或操作是 sub，就提前返回
            String take=ir.emit(lines,"icmp "+op+" "+V4+" "+a+", "+b); // 按原来的比较方式生成每一路的条件
            return ir.emit(lines,"select <4 x i1> "+take+", "+V4+" "+a+", "+V4+" "+b); // 各路按自己的条件选出对应的值，返回结果名
        } // combinePrefix 处理完毕

        private String prefixValue(String rhs) { // 生成前缀运算并接入上一组的状态
            String op=prefixRule; // 把 prefixRule 作为运算符
            boolean additive=op.equals("add") || op.equals("sub"); // 判断操作是 add 或操作是 sub
            Matcher update=(additive?BINARY:CHOICE).matcher(rhs); // 用这里的正则匹配 rhs
            if (!update.matches()) return null; // 如果没有匹配到模式 update，就返回 null
            String term=vector(update.group(update.group(2).equals(prefixState)?3:2)); // 取得已有向量值，或广播循环不变量
            if (term==null) return null; // term 还没确定时，返回 null
            String operand=term; // 把 term 作为当前的 operand
            for (int distance:List.of(1,2)) { // 逐个处理这几个候选项
                List<String> shift=new ArrayList<>(); // 新建 shift 列表，按处理顺序存放结果
                for (int j=0;j<4;j++) { // 从 0 开始，用 j 依次处理 4 项
                    int k=reverse?j+distance:j-distance; // 按倒序处理时取 j+distance，否则取 j-distance
                    if (k<0 || k>3) k=additive?4:(reverse?3:0); // 若 k 小于 0 或 k 大于 3，就标记 additive 为真时取 4，否则取 reverse?3:0
                    shift.add("i32 "+k); // 把当前结果加入 shift
                } // 本轮处理完，更新 j 再检查循环条件
                String moved=ir.emit(lines,"shufflevector "+V4+" "+term+", "+V4+ // 重排向量各路，准备配对计算
                        " zeroinitializer, "+V4+" <"+String.join(", ",shift)+">"); // 空出的位置补零，让每一路只合并排在它前面的项
                term=combinePrefix(additive?"add":op,term,moved); // 合并两个向量的加减或极值结果
            } // 对 distance 的处理结束，继续看下一项
            String lane=reverse?"zeroinitializer":"<i32 3, i32 3, i32 3, i32 3>"; // 按“按倒序处理”的判断结果选择向量中的一路的取值
            String prior=ir.emit(lines,"shufflevector "+V4+" "+values.get(prefixState)+", "+V4+ // 重排向量各路，准备配对计算
                    " poison, "+V4+" "+lane); // 用相同的选取规则，把需要的那一路复制到各个位置
            String result=combinePrefix(op,prior,term); // 合并两个向量的加减或极值结果

            return result; // 把 prefixValue 得到的结果交回调用者
        } // prefixValue 处理完毕

        String mask(String operand) { // 构造通道选择所需的掩码
            if (operand.equals("false")) return "zeroinitializer"; // 如果 operand 与假相同，就返回 “zeroinitializer”
            if (operand.equals("true")) return "<i1 true, i1 true, i1 true, i1 true>"; // 如果 operand 与真相同，就提前返回
            return values.get(operand); // 按名字查找当前这一步可以使用的值并返回
        } // mask 处理完毕

        String constantProduct(String x,int multiplier) { // 将适合的常量乘积拆成移位和加减
            List<Integer> positive=new ArrayList<>(), negative=new ArrayList<>(); // 分别记录正向累加项、是否为负数
            long rest=multiplier; // 把 multiplier 作为当前的 rest
            for (int bit=0;rest>0;bit++,rest>>>=1) { // 逐位查看二进制，处理完最低位就把数右移
                if ((rest&1)==0) continue; // 如果 rest&1 为零，就跳过这一项
                if ((rest&3)==3) {negative.add(bit);rest++;} // rest&3 等于 3 时，把 bit 加入 negative，把 rest 加一
                else positive.add(bit); // 把 bit 加入 positive
            } // 本轮处理完，更新 bit 再检查循环条件
            if (multiplier<=3 || positive.size()+negative.size()>4) // 检查数量和结构限制，有一项不合要求就提前返回
                return ir.emit(lines,"mul "+V4+" "+x+", "+vector(Integer.toString(multiplier))); // 逐路把两项相乘，返回结果名
            String acc=null; // 先用 null 表示 acc 还没确定
            for (List<Integer> group:List.of(positive,negative)) for (int bit:group) { // 逐个处理这几个候选项
                String part=bit==0?x:ir.emit(lines,"shl "+V4+" "+x+", "+vector(Integer.toString(bit))); // 根据条件决定是否逐路左移，相当于乘以对应的 2 的幂
                acc=acc==null?part:ir.emit(lines,(group==positive?"add ":"sub ")+V4+" "+acc+", "+part); // 根据条件决定是否逐路把两项加起来
            } // 对 bit 的处理结束，继续看下一项
            return acc; // 返回 acc，供调用者继续使用
        } // constantProduct 处理完毕

        boolean emitPack(String iv, int lane, Map<String,String> sums, boolean positiveIndex) { // 翻译一组指令，更新各通道的结果映射
            if (lane==0) origin=iv; // 若 lane 为零，就把 iv 作为当前的 origin
            position=reverse?-lane:lane; // 按倒序处理时取 -lane，否则取 lane
            values.clear(); // 清空当前可用的值，避免沿用上次的记录
            laneQuotients.clear(); // 清空各路已经计算的商，避免沿用上次的记录
            values.putAll(sums); // 把 sums 合并进 values
            values.putAll(prepared); // 把 prepared 合并进 values
            for (String line:instructions) { // 从 instructions 中逐个取出 line
                int at=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
                String dst=at<0 ? null : line.substring(0,at); // 取等号左侧定义的结果名，条件不符就留空
                String rhs=at<0 ? line : line.substring(at+3); // 按“这行没有定义新值”的判断结果选择等号右侧的表达式的取值
                Matcher gep=ARRAY_GEP.matcher(rhs), load=VECTOR_LOAD.matcher(rhs), store=VECTOR_STORE.matcher(rhs); // 分别匹配数组元素寻址和向量读取和向量写入
                Matcher op=BINARY.matcher(rhs); // 按整数二元运算的格式匹配，提取运算符和左右两项
                Matcher compare=COMPARE.matcher(rhs), choice=CHOICE.matcher(rhs), extend=EXTEND.matcher(rhs); // 分别匹配整数比较和整数 select 和布尔值到整数的零扩展
                Matcher logic=LOGIC.matcher(rhs); // 尝试匹配逻辑运算
                if (!compare.matches()) compare=VEC_UNSIGNED.matcher(rhs); // 若没有匹配到整数比较，就尝试匹配无符号向量运算
                if (!op.matches()) op=VEC_BIT.matcher(rhs); // 若没有匹配到整数二元运算，就尝试匹配向量位运算
                if (prefixState!=null && loop.next().get(prefixState).equals(dst)) { // 检查所需信息是否齐全
                    String scan=prefixValue(rhs); // 生成前缀运算并接入上一组的状态
                    if (scan==null) return false; // scan 还没确定时，返回假
                    values.put(dst,scan); // 把 dst 对应的值更新为 scan
                    continue; // 跳过本轮剩下的代码，继续下一轮
                } // 这个分支到这里结束
                if (gep.matches()) { // 匹配到数组元素寻址时进入这个分支
                    String base=gep.group(2); // 从匹配结果中取出数组基址
                    Distance delta=offsets.get(gep.group(3)); // 查出这个下标相对本组起点偏了多少
                    if (delta==null || local.contains(base)) return false; // 如果 delta 还没确定或 local 中有 base，就返回假
                    if (!allowGuards) { // 这里处理标记 allowGuards 为假的情况
                        Integer begin=constant(loop.start()), end=constant(loop.limit()); // 分别尝试把这几个操作数解析成常量，不能确定时保留 null
                        if (delta.variable!=null || (reverse && delta.amount!=0)) return false; // 如果 delta.variable 已经有值或按倒序处理且 delta.amount 不为零，就返回假
                        if (delta.amount<0 && (begin==null || begin+delta.amount<Integer.MIN_VALUE)) return false; // 检查有符号整数的下界，满足条件时返回假
                        if (delta.amount>1 && (end==null || end-1L+delta.amount>Integer.MAX_VALUE)) return false; // 检查结果是否会超出整数范围，满足条件时返回假
                    } // 这个分支到这里结束
                    addresses.put(dst,new Access(base,delta)); // 记下地址及其来源，按 dst 查找
                    String ptr=ir.emit(lines,"getelementptr " + gep.group(1) + ", ptr " + base + ", i32 0, i32 " + origin); // 按元素类型和下标算地址，暂时不读写内存
                    String distance=offset(delta); // 从下标表达式分离常量与变量偏移
                    if (delta.variable!=null) // delta.variable 已经有值时，按元素类型和下标算地址，暂时不读写内存
                        ptr=ir.emit(lines,"getelementptr i32, ptr "+ptr+", i64 "+distance); // 按元素类型和下标算地址，暂时不读写内存
                    if (position+delta.amount!=0) // 固定偏移相互抵消时，可以少生成一次地址计算
                        ptr=ir.emit(lines,"getelementptr i32, ptr "+ptr+", i64 "+(position+delta.amount)); // 按元素类型和下标算地址，暂时不读写内存
                    values.put(dst,ptr); // 把 dst 对应的值更新为 ptr
                } else if (load.matches() && addresses.containsKey(load.group(1))) { // 检查向量读取的格式和操作数
                    if (lane==0) sequence.add(new MemoryOp(addresses.get(load.group(1)),false)); // 若 lane 为零，就收集各次操作的原始顺序，留给后面统一处理
                    values.put(dst,ir.emit(lines,"load " + V4 + ", ptr " + values.get(load.group(1)) + ", align 4")); // 把这次算出的值记到 values，后面用同一名字就能取到
                } else if (store.matches() && addresses.containsKey(store.group(2))) { // 检查向量写入的格式和操作数
                    String value=vector(store.group(1)); // 取得已有向量值，或广播循环不变量
                    if (value==null) return false; // value 还没确定时，返回假
                    stores.add(store.group(2)); // 把 store 匹配出的第 2 项加入 stores
                    if (lane==0) sequence.add(new MemoryOp(addresses.get(store.group(2)),true)); // 若 lane 为零，就收集各次操作的原始顺序，留给后面统一处理
                    lines.add("store " + V4 + " " + value + ", ptr " + values.get(store.group(2)) + ", align 4"); // 把一批元素写回目标地址
                } else if (compare.matches()) { // 匹配到整数比较时进入这个分支
                    String a=vector(compare.group(2)), b=vector(compare.group(3)); // 准备要逐项比较的两个向量
                    if (a==null || b==null) return false; // 如果 a 还没确定或 b 还没确定时，返回假
                    values.put(dst,ir.emit(lines,"icmp "+compare.group(1)+" "+V4+" "+a+", "+b)); // 把这次算出的值记到 values，后面用同一名字就能取到
                } else if (choice.matches()) { // 匹配到整数 select 时进入这个分支
                    String c=values.get(choice.group(1)), a=vector(choice.group(2)), b=vector(choice.group(3)); // 取出每一路的判断结果和真、假两组候选值
                    if (c==null || a==null || b==null) return false; // 如果 c 还没确定或 a 还没确定或 b 还没确定时，返回假
                    values.put(dst,ir.emit(lines,"select <4 x i1> "+c+", "+V4+" "+a+", "+V4+" "+b)); // 把这次算出的值记到 values，后面用同一名字就能取到
                } else if (logic.matches()) { // 匹配到逻辑运算时进入这个分支
                    String c=values.get(logic.group(1)), a=mask(logic.group(2)), b=mask(logic.group(3)); // 将布尔条件和两个备选结果都按四路处理
                    if (c==null || a==null || b==null) return false; // 如果 c 还没确定或 a 还没确定或 b 还没确定时，返回假
                    values.put(dst,ir.emit(lines,"select <4 x i1> "+c+", <4 x i1> "+a+", <4 x i1> "+b)); // 把这次算出的值记到 values，后面用同一名字就能取到
                } else if (extend.matches()) { // 匹配到布尔值到整数的零扩展时进入这个分支
                    String c=values.get(extend.group(1)); // 按名字查找当前这一步可以使用的值
                    if (c==null) return false; // c 还没确定时，返回假
                    values.put(dst,ir.emit(lines,"zext <4 x i1> "+c+" to "+V4)); // 把这次算出的值记到 values，后面用同一名字就能取到
                } else if (op.matches() && (op.group(1).equals("srem") || op.group(1).equals("sdiv"))) { // 匹配到整数二元运算且操作是 srem 或操作是 sdiv 时进入这个分支
                    Integer d=constant(op.group(3)); // 检查右操作数能否直接读成整数常量
                    String v=d==null?varyingDivision(op.group(2),op.group(3),op.group(1).equals("srem"), // 按“d 还没确定”的判断结果选择 v 的取值
                            Span.get(spans,op.group(2))): // 把被除数的范围交给它，判断能用哪一种精度
                            division(vector(op.group(2)),d,op.group(1).equals("srem"), // 除数固定时走常量除法，srem 表示最后还要求余数
                            positiveIndex && loop.index().equals(op.group(2)),Span.get(spans,op.group(2))); // 如果被除数就是非负下标，可以省掉处理负数的步骤
                    if (v==null) return false; // v 还没确定时，返回假
                    values.put(dst,v); // 把 dst 对应的值更新为 v
                } else if (op.matches() && !op.group(1).startsWith("sd") && !op.group(1).equals("srem")) { // 这里处理匹配到整数二元运算且 op.group(1) 不以“sd”开头且操作不是 srem 的情况
                    String a=vector(op.group(2)), b=vector(op.group(3)); // 取出左右两个向量，准备让对应位置分别运算
                    if (a==null || b==null) return false; // 如果 a 还没确定或 b 还没确定时，返回假
                    Integer factor=constant(op.group(3)); // 检查右操作数能否直接读成整数常量
                    if (op.group(1).equals("mul") && factor!=null && factor>1) // 检查运算类型和操作数
                        values.put(dst,constantProduct(a,factor)); // 把这次算出的值记到 values，后面用同一名字就能取到
                    else values.put(dst,ir.emit(lines,op.group(1)+" "+V4+" "+a+", "+b)); // 把这次算出的值记到 values，后面用同一名字就能取到
                } else return false; // 返回假，表示这个条件不成立
            } // 对 line 的处理结束，继续看下一项
            for (String name:sums.keySet()) sums.put(name,values.get(loop.next().get(name))); // 依次检查累加项中登记的名字，记下累加项，按 name 查找
            return true; // 返回真，表示这个条件成立
        } // emitPack 处理完毕
    } // VectorPack 的定义到这里结束

    private VectorPack storePlan(Loop l,BasicBlock entry,boolean inclusive,boolean reverse) { // 处理可丢弃的写入并建立向量计划
        if (ir.branches.discardSlots.isEmpty()) return new VectorPack(l); // 没有用来丢弃写入的临时槽，就按原循环制定向量化方案
        Map<String,Integer> sizes=new LinkedHashMap<>(); // 建表记录对象大小
        int capacity=Integer.MAX_VALUE; // 先用类型的极值初始化 capacity，方便后面比较
        BasicBlock copy=new BasicBlock(l.body().name); // 新建保存 copy 路径指令的基本块
        boolean changed=false; // 开始新一轮，先清掉上次的改动标记
        for (int j=0;j<l.instructions().size();j++) { // 用 j 逐项遍历循环体内的指令
            String line=l.instructions().get(j); // 从 l.instructions() 中查 j 对应的值
            int eq=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            if (eq>=0) { // 这里处理这行定义了新值的情况
                Matcher gep=ARRAY_GEP.matcher(line.substring(eq+3)); // 尝试匹配数组元素寻址
                if (gep.matches() && gep.group(3).equals(l.index()) // 检查数组元素寻址的格式和操作数
                        && (gep.group(2).startsWith("@global.") // 另外还要判断 gep.group(2) 以“@global.”开头
                        || entry.lines.contains(gep.group(2)+" = alloca "+gep.group(1)))) { // 也接受入口里直接分配的数组，因为能查到它的容量
                    Integer size=constant(gep.group(1).substring(1,gep.group(1).indexOf(' '))); // 检查这个操作数能否直接读成整数常量
                    if (size!=null && size>0) sizes.put(line.substring(0,eq),size); // 若 size 已经有值且 size 大于 0，就记下对象大小
                } // 这个分支到这里结束
            } // 这个分支到这里结束
            Matcher pick=POINTER_CHOICE.matcher(line); // 尝试匹配在两个指针间选择的 select
            if (pick.matches() && j+1<l.instructions().size()) { // 找到一个在两条地址间选择的 select，检查下一条是不是往这里写
                boolean enabled=ir.branches.discardSlots.contains(pick.group(4)); // 如果条件为假时写入临时槽，说明为真时才会改动真实数组
                String p=pick.group(enabled?3:4); // 从匹配结果中取出 pick 匹配的内容
                Matcher store=WRITE32.matcher(l.instructions().get(j+1)); // 尝试匹配整数写入
                if (ir.branches.discardSlots.contains(pick.group(enabled?4:3)) && sizes.containsKey(p) // 检查整数写入的格式和操作数
                        && store.matches() && store.group(2).equals(pick.group(1))) { // 下一条必须正好往刚选出的指针写，才能把两条合起来
                    capacity=Math.min(capacity,sizes.get(p)); // 取较小值，确定容量
                    String old=ir.emit(copy.lines,"load i32, ptr "+p); // 从 p 指向的位置读出保存的值
                    String update=store.group(1); // 从匹配结果中取出写入值
                    String result=ir.emit(copy.lines,"select i1 "+pick.group(2)+", i32 " // 用 select 根据条件取值，结果记作 result
                            +(enabled?update:old)+", i32 "+(enabled?old:update)); // 本来就要写时选新值，否则把原值写回原处
                    copy.lines.add("store i32 "+result+", ptr "+p); // 把这次更新的结果写回目标地址
                    j++; // 把 j 加一
                    changed=true; // 记下这次改写，后面还需要检查下标是否落在数组内
                    continue; // 跳过本轮剩下的代码，继续下一轮
                } // 这个分支到这里结束
            } // 这个分支到这里结束
            copy.lines.add(line); // 把当前项加入 copy 的指令
        } // 本轮处理完，更新 j 再检查循环条件
        if (!changed) return new VectorPack(l); // 如果没有改过写入方式，就沿用原来的循环生成方案
        copy.lines.add(terminator(l.body())); // 向 copy 块追加循环体的末行
        VectorPack plan=new VectorPack(new Loop(l.before(),l.head(),copy,l.initial(),l.next(),l.index(),l.limit())); // 将一个循环体翻译为四通道操作
        String low=reverse?l.limit():l.start(), high=reverse?l.start():l.limit(); // 倒序时终点在小的一侧，统一按下界和上界检查
        int min=reverse && !inclusive?-1:0, max=reverse || inclusive?capacity-1:capacity; // 不包含的端点可以落在数组外一格，实际访问仍要在数组内
        if (constant(low)==null || constant(low)<min) // low 的整数值还没确定或 low 的整数值小于 min 时，判断 low 是否大于等于 min
            plan.guards.add(ir.emit(plan.setup,"icmp sge i32 "+low+", "+min)); // 判断 low 是否大于等于 min
        if (constant(high)==null || constant(high)>max) // high 的整数值还没确定或 high 的整数值大于 max 时，判断 high 是否小于等于 max
            plan.guards.add(ir.emit(plan.setup,"icmp sle i32 "+high+", "+max)); // 判断 high 是否小于等于 max
        return plan; // 返回 plan，供调用者继续使用
    } // storePlan 处理完毕

    boolean shortReduction(Map<String,BasicBlock> blocks,Loop l,String sum) { // 根据小范围动态上界生成短归约
        if (!l.start().equals("0") || l.instructions().size()>10 || !l.limit().startsWith("%")) return false; // 检查循环体长度和处理成本，有一项不合要求就返回假
        int count=0; // 把次数设为 0
        for (String line:l.before().lines) { // 逐行检查前置块的指令
            if (!line.startsWith(l.limit()+" = ")) continue; // 检查循环边界和步进条件，满足条件时跳到下一轮
            Matcher rem=BINARY.matcher(line.substring(l.limit().length()+3)); // 按整数二元运算的格式匹配，提取运算符和左右两项
            Integer d=rem.matches() && rem.group(1).equals("srem")?constant(rem.group(3)):null; // 检查右操作数能否直接读成整数常量，条件不符就留空
            if (d!=null && d>=5 && d<=33) count=d-1; // 如果 d 已经有值且 d 至少为 5 且 d 不超过 33，就把 count 改为 d-1
        } // 对 line 的处理结束，继续看下一项
        if (count==0) return false; // 如果 count 为零，就返回假
        int width=(count+3)&-4; // 计算这一批适合一起处理的元素数
        boolean array=false; // 把 array 标为假
        for (String line:l.instructions()) { // 按原顺序检查循环体里的每条计算指令
            int eq=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            if (eq<0 || line.contains(" = call ")) return false; // 如果这行没有定义新值或 line 中有 “= call”，就返回假
            Matcher gep=ARRAY_GEP.matcher(line.substring(eq+3)); // 尝试匹配数组元素寻址
            if (!gep.matches()) continue; // 如果没有匹配到数组元素寻址，就跳过这一项
            if (!gep.group(3).equals(l.index())) return false; // 如果元素下标与循环下标不同，就返回假
            String type=gep.group(1), base=gep.group(2); // 取出数组类型和起始地址，准备检查访问范围
            Integer size=constant(type.substring(1,type.indexOf(' '))); // 检查这个操作数能否直接读成整数常量
            if (size==null || size<width || (!base.startsWith("@global.") // 检查是否涉及额外的内存分配
                    && !blocks.get("entry").lines.contains(base+" = alloca "+type))) return false; // 未满足 shortReduction 的要求，交回调用者处理
            array=true; // 把 array 标为真
        } // 对 line 的处理结束，继续看下一项
        if (!array) return false; // 如果标记 array 为假，就返回假
        Matcher link=COND.matcher(terminator(l.head())); // 尝试提取分支条件以及真、假两个去向
        if (!link.matches() || link.group(3).equals(l.body().name)) return false; // 如果没有匹配到条件跳转或假分支标签与 l.body() 的标签相同，就返回假
        VectorPack pack=new VectorPack(l); // 将一个循环体翻译为四通道操作
        String bound=splat(pack.setup,l.limit()); // 将单个 i32 值复制到四个通道
        String total=null; // 暂时还没有找到总量
        for (int j=0;j<width;j+=4) { // 循环变量 j 从 0 开始，j 小于 width 时继续
            Map<String,String> partial=new LinkedHashMap<>(); // 建表记录各组的部分结果
            partial.put(sum,"zeroinitializer"); // 记下各组的部分结果，按 sum 查找
            if (!pack.emitPack("0",j,partial,true) || partial.get(sum)==null) return false; // 如果 emitPack 的检查未通过或 partial[sum] 还没确定时，返回假
            String lanes="<i32 "+j+", i32 "+(j+1)+", i32 "+(j+2)+", i32 "+(j+3)+">"; // 把各部分拼成 lanes 所需的文本
            String valid=ir.emit(pack.lines,"icmp slt "+V4+" "+lanes+", "+bound); // 逐路判断左边是否小于右边
            String term=ir.emit(pack.lines,"select <4 x i1> "+valid+", "+V4+" "+partial.get(sum)+", "+V4+" zeroinitializer"); // 各路按自己的条件选出对应的值
            total=total==null?term:ir.emit(pack.lines,"add "+V4+" "+total+", "+term); // 根据条件决定是否逐路把两项加起来
        } // 本轮处理完，更新 j 再检查循环条件
        String delta=horizontal(pack.lines,"add",total); // 通过两次重排与合并把四个通道归约成标量
        pack.lines.add(sum+" = add i32 "+l.initial().get(sum)+", "+delta); // 把两项加起来
        String positive=ir.emit(pack.lines,"icmp sgt i32 "+l.limit()+", 0"); // 判断左边是否大于右边
        pack.lines.add(l.index()+" = select i1 "+positive+", i32 "+l.limit()+", i32 0"); // 用 select 根据条件选出要保留的值
        pack.lines.add(l.head().lines.get(l.head().lines.size()-2)); // 向 pack 块追加新指令
        pack.lines.add("br label %"+link.group(3)); // 无条件跳到 link.group 块
        l.head().lines=new ArrayList<>(pack.setup); // 把整理后的指令写回循环头块
        l.head().lines.addAll(pack.lines); // 把 pack 的指令接到 l.head() 块
        blocks.remove(l.body().name); // 从块表移除已被替代的 l.body() 的标签
        return true; // 告诉调用者这次尝试成功了
    } // shortReduction 处理完毕

    boolean vectorizeChain(Map<String,BasicBlock> blocks,Loop l,boolean inclusive,boolean reverse) { // 整理多步加减链，尝试转成向量归约
        if (l.initial().size()<2 || l.initial().size()>3 || l.instructions().size()>38) return false; // 如果循环初值的数量小于 2 或循环初值的数量大于 3 或循环体内的指令数大于 38，就放弃这次改写
        Map<String,List<String>> users=new LinkedHashMap<>(); // 建表记录使用结果的位置
        for (String line:l.instructions()) { // 按原顺序检查循环体里的每条计算指令
            int eq=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            Matcher use=REGISTER.matcher(eq<0?line:line.substring(eq+3)); // 准备找出这段文字里所有以 % 开头的名字
            while (use.find()) users.computeIfAbsent(use.group(),k->new ArrayList<>()).add(line); // 在这条指令里继续查找寄存器名
        } // 对 line 的处理结束，继续看下一项
        for (String seed:l.initial().keySet()) { // 逐个检查循环头里需要从上一轮传过来的值
            if (seed.equals(l.index()) || l.next().containsValue(seed)) continue; // 如果 seed 与循环下标相同或 containsValue 返回真，就跳过这一项
            String current=seed, target=l.next().get(seed); // 从累积变量出发，沿计算过程找到本轮最终更新的值
            List<String> path=new ArrayList<>(), terms=new ArrayList<>(); // 分别记录访问路径、参与计算的各项
            List<Boolean> subtract=new ArrayList<>(); // 准备存放待减去的项
            while (!current.equals(target) && !l.next().containsValue(current)) { // 还没到目标且没碰到别的回传值，就继续跟踪
                List<String> uses=users.get(current); // 查找使用结果的位置，用 current 定位
                if (uses==null || uses.size()!=1) break; // 如果 uses 还没确定或每个结果被使用的次数的数量不是一个，就停止这次查找
                String line=uses.get(0); // 查找每个结果被使用的次数，用 0 定位
                int at=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
                if (at<0) break; // 如果这行没有定义新值，就停止这次查找
                Matcher op=BINARY.matcher(line.substring(at+3)); // 按整数二元运算的格式匹配，提取运算符和左右两项
                if (!op.matches() || !(op.group(1).equals("add") || op.group(1).equals("sub"))) break; // 如果没有匹配到整数二元运算或不满足“操作是 add 或操作是 sub”，就停止这次查找
                boolean left=op.group(2).equals(current), sub=op.group(1).equals("sub"); // 记录累积值是否在左边，以及这一步是不是减法
                if (!left && (sub || !op.group(3).equals(current))) break; // 检查运算类型和操作数，满足条件时停止这次查找
                path.add(line); // 把当前项加入访问路径
                terms.add(op.group(left?3:2)); // 把 op 匹配的内容加入 terms
                subtract.add(sub); // 把 sub 加入 subtract
                current=line.substring(0,at); // 取等号左侧定义的结果名
            } // 重新检查循环条件，决定是否继续
            if (!current.equals(target) || path.size()<2) continue; // 如果 current 与 target 不同或访问路径的数量小于 2，就跳过这一项
            List<String> original=l.body().lines; // 取出循环体中待处理的指令列表
            List<String> grouped=new ArrayList<>(); // 准备存放分组后的内容
            for (String line:original) { // 从原来的内容中逐个取出 line
                if (!path.contains(line)) { grouped.add(line); continue; } // path 中没有 line 时，把当前项加入分组后的内容，跳到下一轮
                if (!line.equals(path.get(path.size()-1))) continue; // 检查数量和结构限制，满足条件时跳到下一轮
                String term=terms.get(0); // 用 0 在参与计算的各项里查找对应项
                for (int i=1;i<terms.size();i++) { // 用 i 逐项遍历参与计算的各项
                    String op=subtract.get(i).equals(subtract.get(0))?"add":"sub"; // 根据条件在 “add” 和 “sub” 中选一个
                    term=ir.emit(grouped,op+" i32 "+term+", "+terms.get(i)); // 按选定的运算生成一条 IR，把结果名存入 term
                } // 本轮处理完，更新 i 再检查循环条件
                grouped.add(target+" = "+(subtract.get(0)?"sub":"add")+" i32 "+seed+", "+term); // 用 seed 减去 term
            } // 对 line 的处理结束，继续看下一项
            l.body().lines=grouped; // 把整理后的指令写回循环体块
            if (vectorize(blocks,l,inclusive,reverse)) return true; // 如果 vectorize 的检查通过，就返回真
            l.body().lines=original; // 把整理后的指令写回循环体块
        } // 对 seed 的处理结束，继续看下一项
        return false; // 未满足 vectorizeChain 的要求，交回调用者处理
    } // vectorizeChain 处理完毕


    private boolean broadcastUpdate(Map<String,BasicBlock> blocks, Loop l) { // 例如 a[j] = a[k] + b[j]。这一批若会写到 k，后几项可能必须读到新值
        if (l.initial().size()!=1 || l.instructions().size()>18) return false; // 如果循环初值的数量不是一个或循环体内的指令数大于 18，就放弃这次改写
        if (l.instructions().stream().noneMatch(s->READ32.matcher(s).matches())) return false; // 检查整数读取的格式和操作数，满足条件时放弃这次改写
        VectorPack pack=new VectorPack(l); // 将一个循环体翻译为四通道操作
        String fixed=null, read=null, store=null; // 分别寻找固定项、读取操作和写回操作
        for (String line:pack.instructions) { // 从 pack.instructions 中逐个取出 line
            Matcher load=READ32.matcher(line), write=WRITE32.matcher(line); // 分别匹配整数读取和整数写入
            if (load.matches() && !pack.local.contains(load.group(2))) { // 匹配到整数读取且 pack.local 中没有读取地址时进入这个分支
                if (fixed!=null || store!=null) return false; // 如果 fixed 已经有值或 store 已经有值，就放弃这次改写
                fixed=load.group(2); // 从匹配结果中取出读取地址
                read=load.group(1); // 从匹配结果中取出读出的结果名
            } // 这个分支到这里结束
            if (write.matches()) { // 匹配到整数写入，接着检查它的操作数
                if (store!=null) return false; // 如果 store 已经有值，就放弃这次改写
                store=write.group(2); // 从匹配结果中取出目标地址
            } // 这一类指令的匹配处理完成
        } // 对 line 的处理结束，继续看下一项
        if (fixed==null || store==null) return false; // 如果 fixed 还没确定或 store 还没确定时，放弃这次改写
        String source=read; // 把 read 作为来源
        pack.instructions.removeIf(line->line.startsWith(source+" = ")); // 按条件从 pack.instructions 中删去不再需要的项
        String iv=ir.fresh(); // 分配一个新的 %p6opt 名字，避免和原有结果冲突
        String loaded=ir.emit(pack.lines,"load i32, ptr "+fixed); // 从 fixed 指向的位置读出保存的值
        pack.prepared=Map.of(read,splat(pack.lines,loaded)); // 建立这次改写用的对照表
        int width=16; // 把每批处理的项数设为 16
        pack.allowGuards=true; // 把 allowGuards 标为真
        for (int pos=0;pos<width;pos+=4) // 循环变量 pos 从 0 开始，pos 小于 width 时继续
            if (!pack.emitPack(iv,pos,Map.of(),false)) return false; // 如果 emitPack 的检查未通过，就放弃这次改写
        Access dest=pack.addresses.get(store); // 从 pack.addresses 中查 store 对应的值
        if (dest==null || dest.offset.variable!=null || dest.offset.amount!=0 // 检查下标偏移是否在允许范围内
                || !pack.checkOffsets(false) || !pack.legalMemory(new MemoryFlow(blocks.values()))) return false; // 未满足 broadcastUpdate 的要求，交回调用者处理

        BasicBlock check=new BasicBlock("p6check"+ir.nextOptimized++); // 新建检查条件的基本块
        BasicBlock scalar=new BasicBlock("p6one"+ir.nextOptimized++); // 新建逐项计算的基本块
        BasicBlock fast=new BasicBlock("p6wide"+ir.nextOptimized++); // 新建批量计算的基本块
        BasicBlock latch=new BasicBlock("p6next"+ir.nextOptimized++); // 新建合并两种步长的基本块
        String limit=ir.emit(pack.setup,"sext i32 "+l.limit()+" to i64"); // 保留符号扩宽整数，给中间计算留出空间
        String threshold=ir.emit(pack.setup,"sub i64 "+limit+", "+(width-1)); // 用左边的值减去右边的值，结果记作 threshold
        String first=ir.emit(pack.setup,"sext i32 "+l.start()+" to i64"); // 保留符号扩宽整数，给中间计算留出空间
        String enter=ir.emit(pack.setup,"icmp slt i64 "+first+", "+threshold); // 判断 first 是否小于 threshold
        for (String guard:pack.guards) enter=ir.emit(pack.setup,"and i1 "+enter+", "+guard); // 从 pack.guards 中逐个取出 guard，所有条件都成立才通过
        String fixedAddress=ir.emit(pack.setup,"ptrtoint ptr "+fixed+" to i64"); // 把指针 fixed 转成 i64
        String next=ir.fresh(); // 分配一个新的 %p6opt 名字，避免和原有结果冲突
        check.lines.add(iv+" = phi i32 [ "+l.start()+", %"+l.before().name+" ], [ "+next+", %"+latch.name+" ]"); // 把初次进入和回跳时的值合到一起
        String base=ir.emit(check.lines,"getelementptr i32, ptr "+dest.base+", i32 "+iv); // 按元素类型和下标算地址，暂时不读写内存
        String address=ir.emit(check.lines,"ptrtoint ptr "+base+" to i64"); // 把指针 base 转成 i64
        String gap=ir.emit(check.lines,"sub i64 "+fixedAddress+", "+address); // 用 fixedAddress 减去 address
        String overlaps=ir.emit(check.lines,"icmp ult i64 "+gap+", "+(4*width)); // 按无符号数判断左边是否小于右边
        check.lines.add("br i1 "+overlaps+", label %"+scalar.name+", label %"+fast.name); // 条件为真就去 scalar，否则去 fast

        Map<String,String> names=new HashMap<>(); // 建表记录原名和新值的对应关系
        names.put(l.index(),iv); // 登记替换关系，后面用 iv 代替循环下标
        names.put(l.condition(),"true"); // 登记替换关系，后面用真代替 l 的循环条件
        for (String line:l.instructions()) { // 按原顺序检查循环体里的每条计算指令
            int at=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            if (at>=0) names.put(line.substring(0,at),ir.fresh()); // 若这行定义了新值，就为这份副本中的结果分配新名字，避免和原定义冲突
            scalar.lines.add(renameValues(line,names)); // 复制这条指令，同时换成当前路径的新名字
        } // 对 line 的处理结束，继续看下一项
        String one=names.get(l.next().get(l.index())); // 查出循环下标的回边值在替换表里对应的新值
        scalar.lines.add("br label %"+latch.name); // 让当前块直接跳到 latch
        fast.lines.addAll(pack.lines); // 把 pack 的指令接到 fast 块
        String many=ir.emit(fast.lines,"add i32 "+iv+", "+width); // 让 iv 加上 width
        fast.lines.add("br label %"+latch.name); // 让当前块直接跳到 latch
        latch.lines.add(next+" = phi i32 [ "+one+", %"+scalar.name+" ], [ "+many+", %"+fast.name+" ]"); // 为每条来边列出对应的值，运行时只取其中一个
        String wide=ir.emit(latch.lines,"sext i32 "+next+" to i64"); // 保留符号，把 next 从 i32 转为 i64
        String more=ir.emit(latch.lines,"icmp slt i64 "+wide+", "+threshold); // 判断 wide 是否小于 threshold
        latch.lines.add("br i1 "+more+", label %"+check.name+", label %"+l.head().name); // 条件为真就去 check，否则去循环头
        l.before().lines.remove(l.before().lines.size()-1); // 移除 l.before() 的旧终结指令，为新跳转留位置
        l.before().lines.addAll(pack.setup); // 把 pack.setup 接到 l.before() 块
        l.before().lines.add("br i1 "+enter+", label %"+check.name+", label %"+l.head().name); // 条件为真就去 check，否则去循环头
        l.head().lines.set(0,l.head().lines.get(0)+", [ "+next+", %"+latch.name+" ]"); // 把改写后的内容放回循环头的指令的对应位置
        for (var block:List.of(check,scalar,fast,latch)) blocks.put(block.name,block); // 逐个处理这几个新块，按名字登记到块表，把 block 按标签加入块表
        return true; // 告诉调用者这次尝试成功了
    } // broadcastUpdate 处理完毕

    boolean vectorize(Map<String,BasicBlock> blocks, Loop l, boolean inclusive,boolean reverse) { // 组织向量计算、循环更新、退出和剩余迭代
        if (l.initial().size()>3 || l.instructions().size()>38) return false; // 如果循环初值的数量大于 3 或循环体内的指令数大于 38，就放弃这次改写
        if (new HashSet<>(l.next().values()).size()!=l.next().size()) return false; // 检查数量和结构限制，满足条件时放弃这次改写
        int width=16; // 把每批处理的项数设为 16
        Integer start=constant(l.start()), end=constant(l.limit()); // 分别尝试把这几个操作数解析成常量，不能确定时保留 null
        long count=start==null || end==null?Long.MAX_VALUE:(reverse?(long)start-end:(long)end-start)+(inclusive?1:0); // 根据方向算迭代次数，端点不确定就用最大长整数表示未知
        if (count<width) return false; // 如果 count 小于 width，就放弃这次改写
        if (!inclusive && !reverse && broadcastUpdate(blocks,l)) return true; // 正向且不含上界时，先尝试把同一个更新值复制到多项

        Map<String,String> seeds=new LinkedHashMap<>(), extrema=new LinkedHashMap<>(); // 分别记录各个状态的起始值、extrema
        Winner winner=indexedExtremum(l,reverse); // 找出同时维护极值与位置的循环

        boolean fixed=winner!=null && count<=48 && l.instructions().size()<=14 // 轮数不超过 48 的短循环，单独考虑直接找出极值及位置
                && (!inclusive || end!=(reverse?Integer.MIN_VALUE:Integer.MAX_VALUE)); // 包含端点时还要保证最后一次更新下标不会溢出
        if (fixed) width=((int)count/4)*4; // 若满足固定长度的条件，就计算这一批适合一起处理的元素数
        String prefix=null, rule=null; // 先假设只需要最终结果，找到中途使用时再记录变量和规则
        for (String name:l.initial().keySet()) { // 逐个检查循环头里需要从上一轮传过来的值
            if (name.equals(l.index())) continue; // 如果 name 与循环下标相同，就跳过这一项
            if (winner!=null && winner.includes(name)) { // 这里处理 winner 已经有值且 includes 的检查通过的情况
                seeds.put(name,ir.fresh()); // 记下各个状态的起始值，按 name 查找
                continue; // 跳过本轮剩下的代码，继续下一轮
            } // 这个分支到这里结束
            int uses=0; // 把 uses 设为 0
            boolean updated=false, observed=false; // 分开记是否找到更新，以及更新后的值在本轮有没有人读
            String operation=null; // 暂时还没有找到运算方式
            for (String line:l.instructions()) { // 按原顺序检查循环体里的每条计算指令
                Matcher m=REGISTER.matcher(line); // 准备找出这段文字里所有以 % 开头的名字
                while(m.find()) { // 在这条指令里继续查找寄存器名
                    if (m.group().equals(name)) uses++; // 若当前寄存器名与 name 相同，就把每个结果被使用的次数加一
                    if (m.group().equals(l.next().get(name)) && m.start()!=0) observed=true; // 若当前寄存器名与 name 的回边值相同且 m 的起点不为零，就记下中间结果还会被读取
                } // 重新检查循环条件，决定是否继续
                if (line.startsWith(l.next().get(name)+" = ")) { // 找到给下一轮准备新值的那条指令
                    String rhs=line.substring(line.indexOf(" = ")+3); // 跳过等号和空格，只保留右侧的计算内容
                    String kind=extremum(l,name,rhs); // 识别由比较与选择组成的极值更新
                    if (kind!=null) { // 这里处理 kind 已经有值的情况
                        extrema.put(name,kind); // 在 extrema 中记录 name 对应 kind
                        operation=kind; // 把 kind 作为运算方式
                        updated=true; // 记住已经找到了更新指令
                        continue; // 跳过本轮剩下的代码，继续下一轮
                    } // 这个分支到这里结束
                    Matcher op=BINARY.matcher(rhs); // 按整数二元运算的格式匹配，提取运算符和左右两项
                    if (!op.matches() || !((op.group(1).equals("add") && (op.group(2).equals(name) || op.group(3).equals(name))) // 检查整数二元运算的格式和操作数
                            || (op.group(1).equals("sub") && op.group(2).equals(name)))) return false; // 未满足 vectorize 的要求，交回调用者处理
                    operation=op.group(1); // 从匹配结果中取出运算符
                    updated=true; // 记住已经找到了更新指令
                } // 这个分支到这里结束
            } // 对 line 的处理结束，继续看下一项
            if (!updated || uses!=(extrema.containsKey(name)?2:1) || l.initial().containsKey(l.next().get(name))) return false; // 检查结果是否还有其他用途，有一项不合要求就放弃这次改写
            if (observed) { // 这里处理中间结果还会被其他指令读取的情况
                if (l.initial().size()!=2 || l.initial().get(name).equals("undef")) return false; // 如果循环初值的数量不等于 2 或 name 的初值与 “undef” 相同，就放弃这次改写
                prefix=name; // 把 name 作为前缀状态
                rule=operation; // 把 operation 作为计算规则
            } // 对 observed 成立时的处理到这里结束
            seeds.put(name,ir.fresh()); // 记下各个状态的起始值，按 name 查找
        } // 对 name 的处理结束，继续看下一项
        if (prefix==null && !reverse && !inclusive && seeds.size()==1 && extrema.isEmpty() && winner==null // 检查数量和结构限制
                && shortReduction(blocks,l,seeds.keySet().iterator().next())) return true; // 告诉调用者这次尝试成功了
        if (winner==null && prefix==null && count>=32 && count!=Long.MAX_VALUE // 检查循环体长度和处理成本
                && l.instructions().size()>3 && l.instructions().size()<=18 && l.instructions().stream() // 只给规模适中的循环体尝试这种较大的分组
                    .noneMatch(s->s.contains(" = sdiv ") || s.contains(" = srem "))) { // 有除法或取余时，跳过这一组宽度选择规则
            for (int candidate=32;candidate>=16;candidate-=4) { // 一批能处理多少个元素和一条指令有几路是两回事
                if (count%candidate<4) { width=candidate; break; } // count%candidate 小于 4 时，把 width 改为 candidate，停止这次查找
            } // 本轮处理完，更新 candidate 再检查循环条件
        } // 这个分支到这里结束
        long finalIndex=count==Long.MAX_VALUE?0:(long)start+(reverse?-count:count); // 按“count 等于 long 上限”的判断结果选择 finalIndex 的取值
        boolean countedStore=l.initial().size()==1 && count>=64 && count<=Integer.MAX_VALUE // 识别只回传下标、至少执行 64 次且次数能放进 i32 的循环
                && finalIndex>=Integer.MIN_VALUE && finalIndex<=Integer.MAX_VALUE // 退出时的下标也必须能用 i32 表示
                && l.instructions().size()<=16 // 限制每轮最多 16 条指令，避免一次复制太多
                && l.instructions().stream().anyMatch(v->READ32.matcher(v).matches()) // 循环里至少要有一次整数读取
                && l.instructions().stream().anyMatch(v->WRITE32.matcher(v).matches()) // 同时得有把整数写回内存的操作
                && l.instructions().stream().anyMatch(v->v.contains(" = srem i32 ")); // 再确认存在求余，才采用下面专门的分组方法
        if (countedStore) { // 这里处理标记 countedStore 为真的情况
            for (int w=16;w<=32;w+=4) if (count%w<count%width) width=w; // 循环变量 w 从 16 开始，w 不超过 32 时继续
        } // 对 countedStore 成立时的处理到这里结束
        if (winner==null && prefix==null && count>=32 && l.instructions().size()<=18 // 检查整数读取的格式和操作数
                && l.instructions().stream().anyMatch(s->READ32.matcher(s).matches()) // 这个分组策略要求循环里有读取操作
                && l.instructions().stream().noneMatch(s->s.contains(" = srem ") || s.contains(" = sdiv ")) // 如果含有取余或除法，就不走这一条
                && (count==Long.MAX_VALUE || count%32<=count%width+4)) width=32; // 把每批处理的项数设为 32
        VectorPack pack=storePlan(l,blocks.get("entry"),inclusive,reverse); // 处理可丢弃的写入并建立向量计划
        pack.prefixState=prefix; // 把 prefix 作为当前的 prefixState
        pack.prefixRule=rule; // 把 rule 作为当前的 prefixRule
        pack.boundPrefix(); // 推导前缀极值计算中的取值界
        pack.allowGuards=true; // 把 allowGuards 标为真
        pack.reverse=reverse; // 把传入的 reverse 保存在当前对象中
        String iv=ir.fresh(); // 分配一个新的 %p6opt 名字，避免和原有结果冲突
        Map<String,String> sums=new LinkedHashMap<>(seeds); // 复制各个状态的起始值，后面的修改只影响这份副本
        Map<String,String> alternate=new LinkedHashMap<>(); // 建表记录备用结果
        if (winner!=null) for (String name:seeds.keySet()) alternate.put(name,ir.fresh()); // 这里处理 winner 已经有值的情况
        Map<String,String> odd=new LinkedHashMap<>(alternate); // 复制备用结果，后面的修改只影响这份副本
        for (int pos=0;pos<width;pos+=4) { // 每次发射一组四路运算，处理 16 项需要分成四组
            String sub=reverse && pos==0 ? ir.emit(pack.lines,"add i32 "+iv+", -3") : iv; // 根据条件决定是否让 iv 加上 -3
            boolean positiveIndex=reverse?end!=null && end>=0: // 按“按倒序处理”的判断结果选择 positiveIndex 的取值
                    start!=null && start>=0 && (!inclusive || (end!=null && end<Integer.MAX_VALUE)); // 检查下标能否一直保持非负，含上界时还要防止加一溢出
            if (!pack.emitPack(sub,pos,winner!=null && pos%8==4?odd:sums,positiveIndex)) return false; // 如果 emitPack 的检查未通过，就放弃这次改写
        } // 本轮处理完，更新 pos 再检查循环条件
        if ((pack.addresses.isEmpty() && sums.isEmpty()) || odd.containsValue(null)) return false; // 如果 pack.addresses 为空且 sums 为空或 containsValue 返回真，就放弃这次改写
        if (!pack.checkOffsets(inclusive) || !pack.legalMemory(new MemoryFlow(blocks.values())) || sums.containsValue(null)) return false; // 检查所需信息是否齐全，有一项不合要求就放弃这次改写
        if (winner!=null && winner.last() && start==null) // 检查所需信息是否齐全
            pack.guards.add(ir.emit(pack.setup,"icmp ne i32 "+l.start()+", "+winner.startPosition(l,reverse))); // 检查两边是否不同
        if (winner!=null && inclusive) { // 这里处理 winner 已经有值且比较条件包括等号的情况
            int extreme=reverse?Integer.MIN_VALUE:Integer.MAX_VALUE; // 按倒序处理时取整数下限，否则取整数上限
            if (end!=null && end==extreme) return false; // 如果 end 已经有值且 end 等于 extreme，就放弃这次改写
            if (end==null) pack.guards.add(ir.emit(pack.setup,"icmp ne i32 "+l.limit()+", "+extreme)); // 若 end 还没确定时，检查两边是否不同
        } // 这个分支到这里结束
        BasicBlock fast=new BasicBlock("p6vec"+ir.nextOptimized++), exit=new BasicBlock("p6end"+ir.nextOptimized++); // 为不同的执行路径分别创建基本块
        String wide=ir.emit(pack.setup,"sext i32 "+l.limit()+" to i64"); // 保留符号扩宽整数，给中间计算留出空间
        String threshold=ir.emit(pack.setup,(reverse?"add":"sub")+" i64 "+wide+", "+(width-(inclusive?2:1))); // 按扫描方向平移整组的边界，判断剩下的元素是否够处理一组
        String first=ir.emit(pack.setup,"sext i32 "+l.start()+" to i64"); // 保留符号扩宽整数，给中间计算留出空间
        String test=reverse?"icmp sgt i64 ":"icmp slt i64 "; // 按倒序处理时取 “icmp sgt i64”，否则取 “icmp slt i64”
        String enter=ir.emit(pack.setup,test+first+", "+threshold); // 按选定的运算生成一条 IR，把结果名存入 enter
        for (String safe:pack.guards) enter=ir.emit(pack.setup,"and i1 "+enter+", "+safe); // 从 pack.guards 中逐个取出 safe，所有条件都成立才通过
        String inc=ir.emit(pack.lines,"add i32 "+iv+", "+(reverse?-width:width)); // 把两项加起来，结果记作 inc
        String wideNext=ir.emit(pack.lines,"sext i32 "+inc+" to i64"); // 保留符号，把 inc 从 i32 转为 i64
        String repeat=ir.emit(pack.lines,test+wideNext+", "+threshold); // 按选定的运算生成一条 IR，把结果名存入 repeat
        fast.lines.add(iv+" = phi i32 [ "+l.start()+", %"+l.before().name+" ], [ "+inc+", %"+fast.name+" ]"); // 把初次进入和回跳时的值合到一起
        Map<String,String> direct=new LinkedHashMap<>(); // 建表记录直接对应关系
        direct.put(iv,l.start()); // 记下直接对应关系，按 iv 查找
        for (String name:seeds.keySet()) { // 依次检查各个状态的起始值中登记的名字
            String init=extrema.containsKey(name) || name.equals(prefix)?splat(pack.setup,l.initial().get(name)):"zeroinitializer"; // 求极值或需要中途结果时，要把初值带入四路计算
            if (winner!=null && winner.includes(name)) // winner 已经有值且 includes 的检查通过时，将单个 i32 值复制到四个通道
                init=splat(pack.setup,name.equals(winner.value())?l.initial().get(name):winner.startPosition(l,reverse)); // 将单个 i32 值复制到四个通道
            direct.put(seeds.get(name),init); // 记下直接对应关系，按 seeds[name] 查找
            if (winner!=null) direct.put(alternate.get(name),init); // 若 winner 已经有值，就记下直接对应关系
            fast.lines.add(seeds.get(name)+" = phi "+V4+" [ "+init+", %"+l.before().name+" ], [ "+sums.get(name)+", %"+fast.name+" ]"); // 把初次进入和回跳时的值合到一起
            if (winner!=null) fast.lines.add(alternate.get(name)+" = phi "+V4+" [ "+init+", %"+l.before().name+" ], [ "+odd.get(name)+", %"+fast.name+" ]"); // 若 winner 已经有值，就把初次进入和回跳时的值合到一起
        } // 对 name 的处理结束，继续看下一项
        fast.lines.addAll(pack.lines); // 把 pack 的指令接到 fast 块
        fast.lines.add("br i1 "+repeat+", label %"+fast.name+", label %"+exit.name); // 条件为真就去 fast，否则去 exit
        Map<String,String> tail=new LinkedHashMap<>(); // 建表记录收尾时使用的值
        tail.put(l.index(),inc); // 记下收尾时使用的值，按循环下标查找
        if (winner!=null) { // 这里处理 winner 已经有值的情况
            joinWinners(exit.lines,winner,reverse,sums,odd); // 合并两组候选，按方向与平局规则选位置
            combineWinner(exit.lines,l,winner,reverse,sums,tail); // 按比较条件合并获胜值及位置
        } // 这个分支到这里结束
        for (String name:seeds.keySet()) { // 依次检查各个状态的起始值中登记的名字
            if (winner!=null && winner.includes(name)) continue; // 如果 winner 已经有值且 includes 的检查通过，就跳过这一项
            if (name.equals(prefix)) { // 这里处理 name 与 prefix 相同的情况
                tail.put(name,ir.emit(exit.lines,"extractelement "+V4+" "+sums.get(name)+", i32 "+(reverse?0:3))); // 记下收尾时使用的值，按 name 查找
                continue; // 跳过本轮剩下的代码，继续下一轮
            } // 这个分支到这里结束
            String sum=l.initial().get(name); // 查找从循环外第一次进入时带来的值
            for (int j=0;j<4;j++) { // 从 0 开始，用 j 依次处理 4 项
                String lane=ir.emit(exit.lines,"extractelement "+V4+" "+sums.get(name)+", i32 "+j); // 取出向量中的一个元素作为标量
                if (extrema.containsKey(name)) { // 这里处理 extrema 中有 name 的情况
                    String take=ir.emit(exit.lines,"icmp "+extrema.get(name)+" i32 "+lane+", "+sum); // 按原来的比较方式生成新的判断结果
                    sum=ir.emit(exit.lines,"select i1 "+take+", i32 "+lane+", i32 "+sum); // take 为真时取 lane，否则取 sum
                } else sum=ir.emit(exit.lines,"add i32 "+sum+", "+lane); // 让 sum 加上 lane
            } // 本轮处理完，更新 j 再检查循环条件
            tail.put(name,sum); // 记下收尾时使用的值，按 name 查找
        } // 对 name 的处理结束，继续看下一项
        if (fixed && pack.guards.isEmpty()) { // 这里处理满足固定长度的条件且 pack.guards 为空的情况
            List<String> straight=new ArrayList<>(pack.setup); // 复制 pack.setup，后面的修改只影响这份副本
            for (String line:pack.lines) straight.add(renameValues(line,direct)); // 逐行检查 pack 的指令，复制这条指令，同时换成当前路径的新名字
            for (String line:exit.lines) straight.add(renameValues(line,direct)); // 逐行检查出口块的指令，复制这条指令，同时换成当前路径的新名字
            for (int k=width;k<count;k++) { // 循环变量 k 从 width 开始，k 小于 count 时继续
                Map<String,String> names=new LinkedHashMap<>(tail); // 复制收尾时使用的值，后面的修改只影响这份副本
                names.put(l.condition(),"true"); // 登记替换关系，后面用真代替 l 的循环条件
                for (String line:l.instructions()) { // 按原顺序检查循环体里的每条计算指令
                    int at=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
                    if (at>=0) names.put(line.substring(0,at),ir.fresh()); // 若这行定义了新值，就为这份副本中的结果分配新名字，避免和原定义冲突
                    straight.add(renameValues(line,names)); // 复制这条指令，同时换成当前路径的新名字
                } // 对 line 的处理结束，继续看下一项
                for (String n:l.initial().keySet()) tail.put(n,renameValues(l.next().get(n),names)); // 逐个检查循环头里需要从上一轮传过来的值，记下收尾时使用的值，按 n 查找
            } // 本轮处理完，更新 k 再检查循环条件
            l.before().lines.addAll(l.before().lines.size()-1,straight); // 把这段指令接到 l.before() 块
            String cond=l.condition(); // 取得循环头用于条件跳转的比较结果名
            String endBlock=terminator(l.head()).substring(terminator(l.head()).lastIndexOf('%')+1); // 从当前文本截出结束块
            l.head().lines.clear(); // 清空循环头的指令，避免沿用上次的记录
            for (String n:l.initial().keySet()) l.head().lines.add(n+" = add i32 "+tail.get(n)+", 0"); // 逐个检查循环头里需要从上一轮传过来的值，加零让值保持不变，同时保留原来的结果名
            l.head().lines.add(cond+" = icmp eq i32 0, 1"); // 检查两边是否相等
            l.head().lines.add("br label %"+endBlock); // 无条件跳到 endBlock 块
            blocks.remove(l.body().name); // 从块表移除已被替代的 l.body() 的标签
            return true; // 告诉调用者这次尝试成功了
        } // 上面的情况会直接返回，其余情况继续往下判断
        exit.lines.add("br label %"+l.head().name); // 让当前块直接跳到循环头
        l.before().lines.remove(l.before().lines.size()-1); // 移除 l.before() 的旧终结指令，为新跳转留位置
        l.before().lines.addAll(pack.setup); // 把 pack.setup 接到 l.before() 块
        l.before().lines.add("br i1 "+enter+", label %"+fast.name+", label %"+l.head().name); // 条件为真就去 fast，否则去循环头
        for(int i=0;i<l.initial().size();i++) { // 用 i 逐项遍历循环初值
            String line=l.head().lines.get(i); // 取出循环头的指令中下标为 i 的那一行
            String name=line.substring(0,line.indexOf(" = ")); // 取等号左侧定义的结果名
            l.head().lines.set(i,line+", [ "+tail.get(name)+", %"+exit.name+" ]"); // 把改写后的内容放回循环头的指令的对应位置
        } // 本轮处理完，更新 i 再检查循环条件
        blocks.put(fast.name,fast); // 把 fast 按标签加入块表
        blocks.put(exit.name,exit); // 把 exit 按标签加入块表

        if (!inclusive && !reverse && !seeds.isEmpty()) // 正向且不含上界的循环有累积量时，再尝试合并重复周期
            new CycleReduction(ir).run(blocks,l,l.head(),fast); // 接入已有向量路径，再尝试周期归约
        return true; // 告诉调用者这次尝试成功了
    } // vectorize 处理完毕

    String horizontal(List<String> code,String op,String value) { // 例如四路分别得到部分和，退出前还要把四个部分加回一个数
        for (String shuffle:List.of("2, i32 3, i32 0, i32 1","1, i32 0, i32 3, i32 2")) { // 逐个处理这几个候选项
            String other=ir.emit(code,"shufflevector "+V4+" "+value+", "+V4+" poison, "+V4+" <i32 "+shuffle+">"); // 重排向量各路，准备配对计算
            value=ir.emit(code,op+" "+V4+" "+value+", "+other); // 按选定的运算生成一条 IR，把结果名存入 value
        } // 对 shuffle 的处理结束，继续看下一项
        return ir.emit(code,"extractelement "+V4+" "+value+", i32 0"); // 取出向量中的一个元素作为标量，返回结果名
    } // horizontal 处理完毕

    Span loadRange(String v) { return Span.get(ir.privateLoads,v); } // 查询被加载元素的已知范围

    boolean firstWins(Loop l,Winner winner) { // 检查首个候选是否必然优于初始值
        Integer seed=constant(l.initial().get(winner.value())); // 检查这个操作数能否直接读成整数常量
        Span domain=ir.privateLoads.get(winner.candidate()); // 查询这个值已经推算出的上下界
        if (seed!=null && domain==null) { // 这里处理 seed 已经有值且 domain 还没确定的情况
            LoopOptimizer.OffsetLoad adj=ir.loops.adjustedLoad(l,winner); // 匹配极值候选中的读取及其加减偏移
            if (adj!=null) domain=adj.at(ir.privateLoads.get(adj.load()), // adj 已经有值时，根据初始偏移推导调整后的值域
                    constant(adj.offset().equals(l.index())?l.start():adj.offset())); // 偏移用的是循环下标时，代入第一轮的起点
        } // 这个分支到这里结束
        if (seed==null || domain==null) return false; // 如果 seed 还没确定或 domain 还没确定时，返回假
        if (winner.predicate().equals("slt")) // 如果要找最小值，就看候选的最大可能值能否胜过初值
            return winner.last()?domain.hi()<=seed:domain.hi()<seed; // 根据条件在 domain.hi()<=seed 和 domain.hi()<seed 中选一个
        return winner.last()?domain.lo()>=seed:domain.lo()>seed; // 根据条件在 domain.lo()>=seed 和 domain.lo()>seed 中选一个
    } // firstWins 处理完毕

    void forwardWinner(Loop l,Winner winner,BasicBlock exit,boolean firstWins) { // 用已知的获胜值替换出口处的重复读取
        LoopOptimizer.OffsetLoad adj=ir.loops.adjustedLoad(l,winner); // 匹配极值候选中的读取及其加减偏移
        if (adj!=null && !firstWins) return; // 如果 adj 已经有值且标记 firstWins 为假，就提前返回
        if ((adj==null && l.instructions().size()!=6) || exit==null || exit.predecessors.size()!=1 // 检查块的前驱和跳转关系
                || !exit.predecessors.contains(l.head())) return; // 提前结束当前方法
        String gep=null,ptr=null; // 先留出位置，找访问获胜下标的地址指令和指针名
        for (String s:l.instructions()) { // 按原顺序检查循环体里的每条计算指令
            Matcher ld=READ32.matcher(s); // 尝试匹配整数读取
            if (ld.matches() && ld.group(1).equals(adj==null?winner.candidate():adj.load())) ptr=ld.group(2); // 检查整数读取的格式和操作数，符合条件时把 ptr 改为读取地址
            if (s.contains(" = getelementptr [")) gep=s; // 检查指针及访问位置，符合条件时把 gep 改为 s
            if (s.startsWith("store ") || s.contains("call ")) return; // 如果这条指令是写入或 s 中有 “call”，就提前返回
        } // 对 s 的处理结束，继续看下一项
        if (ptr==null || gep==null || !gep.startsWith(ptr+" = ")) return; // 检查指针及访问位置，有一项不合要求就提前返回
        Matcher g=ARRAY_GEP.matcher(gep.substring(ptr.length()+3)); // 尝试匹配数组元素寻址
        if (!g.matches() || !g.group(3).equals(l.index())) return; // 如果没有匹配到数组元素寻址或元素下标与循环下标不同，就提前返回
        String root=g.group(2); // 从匹配结果中取出数组基址
        Integer initial=constant(l.initial().get(winner.position())); // 检查这个操作数能否直接读成整数常量
        if (!firstWins && (initial==null || initial<0 || initial>=ir.scans.sentinel.capacity(root))) return; // 检查访问是否在容量以内，满足条件时提前返回
        String prefix="getelementptr "+g.group(1)+", ptr "+root+", i32 0, i32 "; // 拼好寻址指令，后面再补上具体下标
        String address=null; // 暂时还没有找到地址
        for (int i=0;i<exit.lines.size();i++) { // 用 i 逐项遍历出口块的指令
            String s=exit.lines.get(i); // 取出出口块的指令中下标为 i 的那一行
            if (s.startsWith("store ") || s.contains("call ")) return; // 如果这条指令是写入或 s 中有 “call”，就提前返回
            if (s.endsWith(" = "+prefix+winner.position())) address=s.substring(0,s.indexOf(" = ")); // 找到用获胜下标算出的地址，记下等号左边的名字
            Matcher ld=READ32.matcher(s); // 尝试匹配整数读取
            if (address==null || !ld.matches() || !ld.group(2).equals(address)) continue; // 如果 address 还没确定或没有匹配到整数读取或读取地址与 address 不同，就跳过这一项
            List<String> code=new ArrayList<>(); // 准备存放将要生成的指令
            String v=winner.value(); // 从已经选出的极值出发，尝试还原当时读到的数组值
            if (adj!=null) { // 这里处理 adj 已经有值的情况
                String d=adj.offset().equals(l.index())?winner.position():adj.offset(); // 根据条件在 winner 的位置和 adj.offset() 中选一个
                String undo=adj.op().equals("add")?"sub i32 "+v+", "+d: // 原来在读取后加过偏移，反推原值时就要减回去
                        adj.right()?"sub i32 "+d+", "+v:"add i32 "+v+", "+d; // 根据偏移和原值的左右顺序，选择用减法还是加法还原
                v=ir.emit(code,undo); // 按选定的运算生成一条 IR，把结果名存入 v
            } // 这个分支到这里结束
            if (!firstWins) { // 这里处理标记 firstWins 为假的情况
                String slot=ir.emit(code,prefix+initial); // 按选定的运算生成一条 IR，把结果名存入 slot
                String x=ir.emit(code,"load i32, ptr "+slot); // 从 slot 指向的位置读出保存的值
                String old=ir.emit(code,"freeze i32 "+x); // 固定本次使用的值，保证多次引用结果一致
                String same=ir.emit(code,"icmp eq i32 "+winner.position()+", "+initial); // 检查两边是否相等
                v=ir.emit(code,"select i1 "+same+", i32 "+old+", i32 "+v); // same 为真时取 old，否则取 v
            } // 这个分支到这里结束
            code.add(ld.group(1)+" = add i32 "+v+", 0"); // 加零让值保持不变，同时保留原来的结果名
            exit.lines.remove(i); // 从 exit.lines 去掉 i
            exit.lines.addAll(i,code); // 把 i 接到 exit 块
            return; // 提前结束当前方法
        } // 本轮处理完，更新 i 再检查循环条件
    } // forwardWinner 处理完毕

} // Vectorizer 的定义到这里结束
