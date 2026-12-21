package impl; // 和其他优化类放在同一个包，方便共享类和方法

import java.util.*; // 引入存指令、查名字和去重用的集合
import java.util.regex.*; // 用正则从 IR 文本中提取操作数和标签
import static impl.IR.*; // 直接使用 IR 里的类型、指令匹配规则和图操作


final class Arithmetic { // 尽量用乘、移位和比较代替除余，负数仍要向零截断
    private final Optimizer ir; // 保存共享的优化器，生成临时名和调用其他优化时用它
    Arithmetic(Optimizer ir) { this.ir = ir; } // 连接范围分析和 IR 生成器

    private static final Pattern LOW_MASK=Pattern.compile("and i32 (%\\w+), (\\d+)"); // 定义正则，后面用来识别低位掩码

    void composeMaskedValues(Collection<BasicBlock> blocks) { // 合并只关心低位的掩码与算术表达式
        record Low(String root,int scale,int bias,int mask,boolean masked,boolean arithmetic) {} // 保存低位表达式的来源、倍率、偏移与掩码
        for (BasicBlock b:blocks) { // 逐块查找只需要保留低几位的计算
            if (b.lines.stream().anyMatch(s->s.contains(" = call "))) continue; // 检查是否存在影响结果的调用，满足条件时跳到下一轮
            if (b.lines.stream().filter(s->s.contains(" = and i32 ")).limit(2).count()<2) continue; // 检查循环边界和步进条件，满足条件时跳到下一轮
            boolean writes=b.lines.stream().anyMatch(s->s.startsWith("store ")); // 检查是否至少有一项符合条件
            Set<String> indices=new HashSet<>(); // 用集合记录下标信息
            if (writes) for (String use:b.lines) if (use.contains(" = getelementptr ")) // 这里处理标记 writes 为真的情况
                indices.add(use.substring(use.lastIndexOf(' ')+1)); // 收集下标信息，留给后面统一处理
            Map<String,Low> forms=new LinkedHashMap<>(); // 建表记录表达式的组成
            List<String> out=new ArrayList<>(); // 准备存放新生成的指令
            for (String line:b.lines) { // 逐行检查 b 的指令
                int at=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
                if (at<0) { out.add(line);continue; } // 这行没有定义新值时，把这条指令原样加入新列表，跳到下一轮
                String name=line.substring(0,at), rhs=line.substring(at+3); // 区分新定义的结果名和右边真正做的运算
                Matcher bit=LOW_MASK.matcher(rhs),op=BINARY.matcher(rhs); // 分别匹配低位掩码和整数二元运算
                if (bit.matches()) { // 匹配到低位掩码时进入这个分支
                    Integer mask=constant(bit.group(2)); // 检查 bit 匹配出的第 2 项能否直接读成整数常量
                    if (mask!=null && mask>0 && (mask & (mask+1))==0) { // 掩码必须是低位连续的几个 1，例如 7 的二进制是 111
                        String x=bit.group(1); // 取第 1 组内容存入 x
                        Low prev=forms.getOrDefault(x,new Low(x,1,0,Integer.MAX_VALUE,false,false)); // 优先查表达式的组成，查不到就用备用值
                        if (prev.masked && prev.arithmetic && mask<=prev.mask && (!writes || indices.contains(name))) { // 检查是否包含需要检查的内容
                            String term=prev.root; // 取出 prev.root，作为当前项
                            int a=prev.scale&mask, d=prev.bias&mask; // 只保留系数和固定偏移中会影响最后结果的那些位
                            if (a!=1) term=ir.emit(out,"mul i32 "+term+", "+a); // 若 a 不等于 1，就让 term 乘以 a
                            if (d!=0) term=ir.emit(out,"add i32 "+term+", "+d); // 若 d 不为零，就让 term 加上 d
                            line=name+" = and i32 "+term+", "+mask; // 把结果名和右侧计算拼成一条新的 IR 指令
                        } // 这个分支到这里结束
                        forms.put(name,new Low(prev.root,prev.scale,prev.bias,Math.min(mask,prev.mask),true,false)); // 记下表达式的组成，按 name 查找
                    } // 这个分支到这里结束
                } else if (op.matches() && op.group(2).startsWith("%")) { // 匹配到整数二元运算且 op.group(2) 是局部名字时进入这个分支
                    String x=op.group(2); // 从匹配结果中取出左操作数
                    Integer k=constant(op.group(3)); // 检查右操作数能否直接读成整数常量
                    if (k!=null) { // 这里处理 k 已经有值的情况
                        Low v=forms.getOrDefault(x,new Low(x,1,0,Integer.MAX_VALUE,false,false)); // 优先查表达式的组成，查不到就用备用值
                        int a=v.scale,d=v.bias; // 先取出原来的倍数和偏移，再按当前这步运算更新
                        switch (op.group(1)) { // 对照运算符，看它会改变倍数、偏移还是两者
                            case "add" -> d+=k; // 加常数只会增加固定偏移
                            case "sub" -> d-=k; // 减常数只会减小固定偏移
                            case "mul" -> {a*=k;d*=k;} // 乘常数时倍数和偏移都要一起乘
                            case "shl" -> {if (k<0 || k>31) {out.add(line);continue;} a<<=k;d<<=k;} // 合法左移会同时放大两项，位数不合法则保留原指令
                            default -> {out.add(line);continue;} // 其他运算保留原样，继续看下一条
                        } // 结束按不同情况选择处理方式
                        forms.put(name,new Low(v.root,a,d,v.mask,v.masked,true)); // 记下表达式的组成，按 name 查找
                    } // 这个分支到这里结束
                } // 这个分支到这里结束
                out.add(line); // 把这条指令原样加入新列表
            } // 对 line 的处理结束，继续看下一项
            b.lines=out; // 把整理后的指令写回 b 块
        } // 对 b 的处理结束，继续看下一项
    } // composeMaskedValues 处理完毕

    void reduceConstantMultiplication(Collection<BasicBlock> blocks) { // 例如 9*x 可以改成 (x<<3)+x，15*x 可以改成 (x<<4)-x
        for (BasicBlock block : blocks) { // 逐块查找能换成移位加减法的常数乘法
            if (block.lines.size()>100) continue; // 如果当前块有超过 100 条指令，就跳过这一项
            List<String> result = new ArrayList<>(); // 按原顺序收集结果，稍后统一返回或写回
            for (String line : block.lines) { // 逐行检查当前块的指令
                Matcher multiplication = Pattern.compile("(%[A-Za-z0-9_]+) = mul i32 ([^,]+), (.+)").matcher(line); // 按指令格式识别乘法指令
                if (!multiplication.matches()) { result.add(line); continue; } // 没有匹配到模式 multiplication 时，把这条指令原样加入新列表，跳到下一轮
                String x = multiplication.group(2); // 取第 2 组内容存入 x
                Integer multiplier = constant(multiplication.group(3)); // 检查这个操作数能否直接读成整数常量
                if (multiplier == null) { // 这里处理 multiplier 还没确定的情况
                    multiplier = constant(x); // 检查 x 能否直接读成整数常量
                    x = multiplication.group(3); // 取第 3 组内容存入 x
                } // 这个分支到这里结束
                if (multiplier == null || multiplier < 3) { result.add(line); continue; } // multiplier 还没确定或 multiplier 小于 3 时，把这条指令原样加入新列表，跳到下一轮
                long power = (long) multiplier - 1; // 用 multiplier 减去 1，算出幂
                boolean subtract = false; // 把 subtract 标为假
                if ((power & (power - 1)) != 0) { power = (long) multiplier + 1; subtract = true; } // 乘数减一不合适，就试乘数加一，例如 7 可以写成 8 减 1
                if ((power & (power - 1)) != 0) { result.add(line); continue; } // 两边都凑不出 2 的幂就保留原乘法
                String shifted = ir.emit(result, "shl i32 " + x + ", " + Long.numberOfTrailingZeros(power)); // 左移，相当于乘以对应的 2 的幂
                result.add(multiplication.group(1) + " = " + (subtract ? "sub" : "add") + " i32 " + shifted + ", " + x); // 用 shifted 减去 x
            } // 对 line 的处理结束，继续看下一项
            block.lines = result; // 把整理后的指令写回 block 块
        } // 对 block 的处理结束，继续看下一项
    } // reduceConstantMultiplication 处理完毕

    String adjustedReciprocal(List<String> out,String divisor,boolean small) { // 保护除数并生成经过修正的浮点倒数
        String d=ir.emit(out,"freeze i32 "+divisor); // 固定本次使用的值，保证多次引用结果一致
        String zero=ir.emit(out,"icmp eq i32 "+d+", 0"); // 判断 d 是否等于 0
        String safe=ir.emit(out,"select i1 "+zero+", i32 1, i32 "+d); // 在不执行原运算的路径上选用安全的备用值
        String fp=small?"float":"double", word=small?"i32":"i64"; // 小范围配 float 和 i32，大范围配 double 和 i64
        String value=ir.emit(out,"sitofp i32 "+safe+" to "+fp); // 把有符号整数转成浮点数
        String inv=ir.emit(out,"fdiv "+fp+" 1.000000e+00, "+value); // 计算浮点除法
        String bits=ir.emit(out,"bitcast "+fp+" "+inv+" to "+word); // 保留位模式，换一种类型解释
        String more=ir.emit(out,"add "+word+" "+bits+", 1"); // 把两项加起来，结果记作 more
        return ir.emit(out,"bitcast "+word+" "+more+" to "+fp); // 保留位模式，换一种类型解释，返回结果名
    } // adjustedReciprocal 处理完毕

    private record Reciprocal(String multiplier, String magnitude, String adjustment) {} // 缓存除数幅度和计算余数所需的倒数参数

    private Reciprocal prepareReciprocal(List<String> out, String divisor) { // 为固定除数预先计算整数倒数所需的信息
        String d=ir.emit(out,"freeze i32 "+divisor); // 固定本次使用的值，保证多次引用结果一致
        String sign=ir.emit(out,"ashr i32 "+d+", 31"); // 将符号位铺满，负数得到全 1，其他数得到 0
        String flipped=ir.emit(out,"xor i32 "+d+", "+sign); // 找出 d 和 sign 不同的位
        String absolute=ir.emit(out,"sub i32 "+flipped+", "+sign); // 用 flipped 减去 sign
        String zero=ir.emit(out,"icmp eq i32 "+absolute+", 0"); // 判断 absolute 是否等于 0
        String safe=ir.emit(out,"select i1 "+zero+", i32 1, i32 "+absolute); // 在不执行原运算的路径上选用安全的备用值
        String adj=ir.emit(out,"sub i32 "+safe+", 1"); // 用 safe 减去 1
        String wide=ir.emit(out,"zext i32 "+safe+" to i64"); // 高位补零，把 safe 从 i32 转为 i64
        String q=ir.emit(out,"udiv i64 -1, "+wide); // 按无符号数求 -1 除以 wide 的商
        String m=ir.emit(out,"add i64 "+q+", 2"); // 让 q 加上 2
        return new Reciprocal(m,wide,adj); // 把各项信息合成 Reciprocal 返回
    } // prepareReciprocal 处理完毕

    private void directRemainder(List<String> out, String name, String x, Reciprocal reciprocal) { // 利用宽乘积的高低部分构造余数
        String wide=ir.emit(out,"sext i32 "+x+" to i64"); // 保留符号，把 x 从 i32 转为 i64
        String low=ir.emit(out,"mul i64 "+wide+", "+reciprocal.multiplier); // 计算 wide 乘 reciprocal.multiplier，结果记作 low
        String fraction=ir.emit(out,"zext i64 "+low+" to i128"); // 高位补零，把 low 从 i64 转为 i128
        String d=ir.emit(out,"zext i64 "+reciprocal.magnitude+" to i128"); // 高位补零，将值扩到更宽的类型
        String product=ir.emit(out,"mul i128 "+fraction+", "+d); // 让 fraction 乘以 d
        String high=ir.emit(out,"lshr i128 "+product+", 64"); // 把 product 右移 64 位，高位补零
        String result=ir.emit(out,"trunc i128 "+high+" to i32"); // 只保留低位，把 high 从 i128 转为 i32
        String sign=ir.emit(out,"ashr i32 "+x+", 31"); // 将符号位铺满，负数得到全 1，其他数得到 0
        String adjust=ir.emit(out,"and i32 "+sign+", "+reciprocal.adjustment); // 按位与留下两边共同为 1 的位，结果记作 adjust
        out.add(name+" = sub i32 "+result+", "+adjust); // 计算 result 减 adjust
    } // directRemainder 处理完毕

    private static final Pattern VARIABLE_REM = Pattern.compile("(%\\w+) = srem i32 ([^,]+), (%\\w+)"); // 定义正则，后面用来识别变量作除数的取余

    private static final Pattern VARIABLE_QUOTIENT=Pattern.compile("(%\\w+) = sdiv i32 ([^,]+), (%\\w+)"); // 定义正则，后面用来识别变量作除数的商

    private String highMultiplier(List<String> dst,String d) { // 计算用于高位乘法的乘数
        String frozen=ir.emit(dst,"freeze i32 "+d); // 固定本次使用的值，保证多次引用结果一致
        String zero=ir.emit(dst,"icmp eq i32 "+frozen+", 0"); // 判断 frozen 是否等于 0
        String safe=ir.emit(dst,"select i1 "+zero+", i32 1, i32 "+frozen); // 在不执行原运算的路径上选用安全的备用值
        String wide=ir.emit(dst,"sext i32 "+safe+" to i64"); // 保留符号，把 safe 从 i32 转为 i64
        String sign=ir.emit(dst,"ashr i64 "+wide+", 63"); // 将符号位铺满，负数得到全 1，其他数得到 0
        String odd=ir.emit(dst,"or i64 "+sign+", 1"); // 合并 sign 和 1 中为 1 的位
        String reciprocal=ir.emit(dst,"sdiv i64 4611686018427387904, "+wide); // 求 4611686018427387904 除以 wide 的整数商
        String next=ir.emit(dst,"add i64 "+reciprocal+", "+odd); // 让 reciprocal 加上 odd
        return next; // 返回下一轮使用的值
    } // highMultiplier 处理完毕

    private String scaledQuotient(List<String> out,String x,String inverse) { // 通过缩放和乘法生成商
        String a=ir.emit(out,"sext i32 "+x+" to i128"); // 保留符号，把 x 从 i32 转为 i128
        String scale=ir.emit(out,"sext i64 "+inverse+" to i128"); // 保留符号，把 inverse 从 i64 转为 i128
        String product=ir.emit(out,"mul i128 "+a+", "+scale); // 让 a 乘以 scale
        String high=ir.emit(out,"ashr i128 "+product+", 62"); // 把 product 右移 62 位，保留符号
        String sign=ir.emit(out,"lshr i128 "+product+", 127"); // 把 product 右移 127 位，高位补零
        String q=ir.emit(out,"trunc i128 "+high+" to i32"); // 只保留低位，把 high 从 i128 转为 i32
        String adjust=ir.emit(out,"trunc i128 "+sign+" to i32"); // 只保留低位，把 sign 从 i128 转为 i32
        return ir.emit(out,"add i32 "+q+", "+adjust); // 让 q 加上 adjust，返回结果名
    } // scaledQuotient 处理完毕

    private record DivPart(String x,String d,String q,int scale) {} // 记录被除数、除数、商和缩放比例

    private void collectDivisions(List<String> setup,BasicBlock body,Set<String> local) { // 收集可共用计算的除法与缩放项
        Map<String,DivPart> parts=new LinkedHashMap<>(); // 建表记录拆分出来的各项
        List<String> out=new ArrayList<>(); // 准备存放新生成的指令
        for (String line:body.lines) { // 逐行检查循环体的指令
            int cut=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            if (cut<0) {out.add(line);continue;} // 这行没有定义新值时，把这条指令原样加入新列表，跳到下一轮
            Matcher m=BINARY.matcher(line.substring(cut+3)); // 按整数二元运算的格式匹配，提取运算符和左右两项
            if (!m.matches()) {out.add(line);continue;} // 没有匹配到整数二元运算时，把这条指令原样加入新列表，跳到下一轮
            String dst=line.substring(0,cut),op=m.group(1),x=m.group(2),y=m.group(3); // 一次取出结果名、运算符和左右操作数
            if (op.equals("sdiv") || op.equals("srem")) { // 这里处理操作是 sdiv 或操作是 srem 的情况
                if (y.startsWith("%") && !local.contains(y)) // y 是局部名字且 local 中没有 y 时，记下拆分出来的各项，按 dst 查找
                    parts.put(dst,new DivPart(x,y,op.equals("sdiv")?dst:null,1)); // 记下拆分出来的各项，按 dst 查找
            } else if (op.equals("mul") || op.equals("shl")) { // 这里处理操作是 mul 或操作是 shl 的情况
                String v=parts.containsKey(x)?x:y; // parts 中有 x 时取 x，否则取 y
                DivPart a=parts.get(v); // 用 v 在拆分出来的各项里查找对应项
                if (a!=null) { // 这里处理 a 已经有值的情况
                    int k=ir.recurrences.inputScale(m,v); // 从二元表达式提取状态项的倍率
                    if (k!=0) parts.put(dst,new DivPart(a.x,a.d,a.q,k*a.scale)); // 若 k 不为零，就记下拆分出来的各项，按 dst 查找
                } // 这个分支到这里结束
            } else if (op.equals("add") || op.equals("sub")) { // 这里处理操作是 add 或操作是 sub 的情况
                DivPart a=parts.get(x),b=parts.get(y); // 分别查左右两项是否来自前面识别出的商或余数
                if (a!=null && b!=null && (a.q==null)!=(b.q==null) && a.x.equals(b.x) && a.d.equals(b.d)) { // 检查所需信息是否齐全
                    int k=op.equals("sub")?-b.scale:b.scale; // 操作是 sub 时取 -b.scale，否则取 b.scale
                    int quot=a.q!=null?a.scale:k,rem=a.q!=null?k:a.scale; // 分清哪个系数乘在商上，哪个系数乘在余数上
                    String q=a.q!=null?a.q:b.q; // a.q 已经有值时取 a.q，否则取 b.q
                    String product=ir.emit(setup,"mul i32 "+a.d+", "+rem); // 计算 a.d 乘 rem，结果记作 product
                    String coeff=ir.emit(setup,"sub i32 "+quot+", "+product); // 用 quot 减去 product
                    String scaled=ir.emit(out,"mul i32 "+q+", "+coeff); // 让 q 乘以 coeff
                    String value=ir.emit(out,"mul i32 "+a.x+", "+rem); // 计算 a.x 乘 rem，结果记作 value
                    line=dst+" = add i32 "+scaled+", "+value; // 把结果名和右侧计算拼成一条新的 IR 指令
                } // 这个分支到这里结束
            } // 这个分支到这里结束
            out.add(line); // 把这条指令原样加入新列表
        } // 对 line 的处理结束，继续看下一项
        body.lines=out; // 把整理后的指令写回 body 块
    } // collectDivisions 处理完毕

    void lowerInvariantDivision(BasicBlock before, BasicBlock head, BasicBlock fast) { // 将不变除数的准备步骤移出循环体
        Set<String> local=new HashSet<>(); // 用 local 收集不重复的项
        for (BasicBlock block:List.of(head,fast)) for (String line:block.lines) { // 逐个处理这几个候选项
            int end=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            if (end>=0) local.add(line.substring(0,end)); // 若 end 至少为 0，就把当前结果加入 local
        } // 对 line 的处理结束，继续看下一项
        Map<String,Reciprocal> cache=new LinkedHashMap<>(); // 用除数查求余时要用的倒数信息，同一个除数只准备一次
        Map<String,String> inverses=new LinkedHashMap<>(); // 另外存放求商用的乘数，求余和求商使用的公式不同
        List<String> setup=new ArrayList<>(), lines=new ArrayList<>(); // setup 存只需在循环前做一次的准备，lines 存每轮执行的指令
        collectDivisions(setup,fast,local); // 收集可共用计算的除法与缩放项
        for (String line:fast.lines) { // 逐行检查批量路径的指令
            Matcher m=VARIABLE_REM.matcher(line); // 先看是不是用变量作除数的取余
            boolean rem=m.matches(); // 记住这条指令是否在求余，后面还要区分只求商的情况
            if (!rem) m=VARIABLE_QUOTIENT.matcher(line); // 如果不求余，再看是不是用变量作除数的除法
            if ((!rem && !m.matches()) || local.contains(m.group(3))) { // 两种都不匹配，或除数在循环里才算出来，就不能在循环外准备倒数
                lines.add(line); // 无法提前准备的指令原样留下
                continue; // 跳过本轮剩下的代码，继续下一轮
            } // 这个分支到这里结束
            String dst=m.group(1),x=m.group(2),d=m.group(3); // 取出结果名、被除数和除数，准备检查后面怎么使用
            if (rem) { // 原操作要的是余数，就不用先生成完整的商
                Reciprocal r=cache.computeIfAbsent(d,k->prepareReciprocal(setup,k)); // 第一次见到这个除数才准备求余参数，之后查 cache 就行
                directRemainder(lines,dst,x,r); // 用准备好的参数生成求余指令，结果名保持不变
                continue; // 已处理过求余，跳过下面专门求商的部分
            } // 对 rem 成立时的处理到这里结束
            String inv=inverses.computeIfAbsent(d,k->highMultiplier(setup,k)); // 查找该除数对应的乘数，第一次见到才在循环外计算
            String q=scaledQuotient(lines,x,inv); // 把每轮的被除数和预先算好的乘数组合起来求商
            lines.add(dst+" = add i32 "+q+", 0"); // 加零保持数值不变，同时把商交给原来的结果名
        } // 对 line 的处理结束，继续看下一项
        before.lines.addAll(before.lines.size()-1,setup); // 在进入循环前的跳转之前插好准备工作，后面每轮直接用
        fast.lines=lines; // 用改写后的指令替换原来的循环体
    } // lowerInvariantDivision 处理完毕

    private String nonnegativeOnEntry(BasicBlock block) { // 分析入口条件是否足以证明值非负
        if (block.predecessors.size()!=1) return null; // 如果当前块的前驱并非恰好 1 个，就返回 null
        BasicBlock pred=block.predecessors.get(0); // 取出第一个前驱，检查从哪里进入当前块
        Matcher branch=COND.matcher(terminator(pred)); // 尝试提取分支条件以及真、假两个去向
        if (!branch.matches() || branch.group(2).equals(branch.group(3))) return null; // 如果没有匹配到条件跳转或真分支标签与假分支标签相同，就返回 null
        boolean yes=branch.group(2).equals(block.name); // 记下真分支标签和当前块的标签是否相同
        String prefix=branch.group(1)+" = "; // 把结果名和右侧计算拼成一条新的 IR 指令
        for (String line:pred.lines) if (line.startsWith(prefix)) { // 逐行检查前驱块的指令
            Matcher m=COMPARE.matcher(line.substring(prefix.length())); // 尝试提取比较方式和左右两个操作数
            if (!m.matches()) return null; // 如果没有匹配到整数比较，就返回 null
            Integer limit=constant(m.group(3)); // 检查右操作数能否直接读成整数常量
            if (limit==null) return null; // limit 还没确定时，返回 null
            boolean positive=switch(m.group(1)) { // 根据比较方式选择是否为正数的计算方式
                case "sgt" -> yes && limit>=-1; // x 大于一个至少为 -1 的整数时，x 必定非负
                case "sge" -> yes && limit>=0; // x 大于等于非负下界时，x 也非负
                case "sle" -> !yes && limit>=-1; // 小于等于不成立，相当于大于，可以用同样的下界
                case "slt" -> !yes && limit>=0; // 小于不成立，相当于大于等于，检查下界是否非负
                default -> false; // 其他比较在这里不足以证明 x 非负
            }; // 结束按不同情况选择处理方式
            if (positive) return m.group(2); // 如果已经确定结果非负，就返回左操作数
        } // 这个分支到这里结束
        return null; // 没有找到合适的结果，交给调用者尝试其他办法
    } // nonnegativeOnEntry 处理完毕

    void remainderTests(Collection<BasicBlock> blocks) { // 识别只用于比较的余数并简化判断
        Map<String,Integer> references=new LinkedHashMap<>(); // 建表记录引用关系
        for (BasicBlock block:blocks) for (String line:block.lines) { // 逐块逐行检查函数里的指令
            Matcher token=REGISTER.matcher(line); // 准备找出这段文字里所有以 % 开头的名字
            while (token.find()) references.merge(token.group(),1,Integer::sum); // 在这条指令里继续查找寄存器名
        } // 对 line 的处理结束，继续看下一项
        for (BasicBlock b:blocks) { // 逐块找出先求余再和常量比较的写法
            Map<String,String> remainders=new LinkedHashMap<>(); // 建表记录已有的余数
            List<String> out=new ArrayList<>(); // 准备存放新生成的指令
            for (String line:b.lines) { // 逐行检查 b 的指令
                int eq=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
                if (eq<0) { out.add(line); continue; } // 这行没有定义新值时，把这条指令原样加入新列表，跳到下一轮
                String name=line.substring(0,eq), rhs=line.substring(eq+3); // 取出左边的结果名和右边的计算式
                if (rhs.startsWith("srem i32 ") && references.getOrDefault(name,0)==2) // 检查取余的输入和用途
                    remainders.put(name,rhs); // 记下已有的余数，按 name 查找
                Matcher cmp=COMPARE.matcher(rhs); // 尝试提取比较方式和左右两个操作数
                if (!cmp.matches() || !(cmp.group(1).equals("eq") || cmp.group(1).equals("ne"))) { // 检查整数比较的格式和操作数
                    out.add(line); continue; // 把这条指令原样加入新列表
                } // 这个分支到这里结束
                int side=remainders.containsKey(cmp.group(2))?2:3; // remainders 中有左操作数时取 2，否则取 3
                Matcher rem=BINARY.matcher(remainders.getOrDefault(cmp.group(side),"")); // 按整数二元运算的格式匹配，提取运算符和左右两项
                Integer r=constant(cmp.group(5-side)); // 检查 cmp 匹配的内容能否直接读成整数常量
                if (!rem.matches() || r==null) { out.add(line); continue; } // 没有匹配到整数二元运算或 r 还没确定时，把这条指令原样加入新列表，跳到下一轮
                Integer divisor=constant(rem.group(3)); // 试着取得常量除数，不能确定就返回 null
                if (divisor==null || divisor==0) { out.add(line); continue; } // divisor 还没确定或 divisor 为零时，把这条指令原样加入新列表，跳到下一轮
                long d=Math.abs((long)divisor); // 取绝对值，结果记作 d
                if (d<=1 || Math.abs((long)r)>=d || (r!=0 && (d&(d-1))==0)) { // 排除除数太小、余数超出范围以及这里不处理的 2 的幂情况
                    out.add(line); continue; // 把这条指令原样加入新列表
                } // 这个分支到这里结束
                int t=Long.numberOfTrailingZeros(d); // 数最低位起连续的 0，确定要移多少位
                String x=rem.group(2); // 从匹配结果中取出左操作数
                if (r==0 && (d&(d-1))==0) { // 这里处理 r 为零且 d&(d-1) 为零的情况
                    String low=ir.emit(out,"and i32 "+x+", "+(d-1)); // 按位与留下两边共同为 1 的位，结果记作 low
                    out.add(name+" = icmp "+cmp.group(1)+" i32 "+low+", 0"); // 按原来的比较方式生成新的判断结果
                    continue; // 跳过本轮剩下的代码，继续下一轮
                } // 这个分支到这里结束
                int odd=(int)(d>>>t), inv=1; // 去掉除数里所有 2 的因子，剩下的奇数从 1 开始求乘法逆元
                for (int j=0;j<5;j++) inv*=2-odd*inv; // 从 0 开始，用 j 依次处理 5 项
                long lo=r>0?0:((long)Integer.MIN_VALUE-r)/d; // r 大于 0 时取 0，否则取 ((long) 整数下限-r)/d
                long hi=r<0?0:((long)Integer.MAX_VALUE-r)/d; // r 小于 0 时取 0，否则取 ((long) 整数上限-r)/d
                int bias=-r*inv-((int)lo<<t); // 用 -r*inv 减去 (int)lo<<t
                String value=ir.emit(out,"mul i32 "+x+", "+inv); // 让 x 乘以 inv
                value=ir.emit(out,"add i32 "+value+", "+bias); // 让 value 加上 bias
                if (t>0) { // 这里处理 t 大于 0 的情况
                    String a=ir.emit(out,"lshr i32 "+value+", "+t); // 把 value 右移 t 位，高位补零
                    String c=ir.emit(out,"shl i32 "+value+", "+(32-t)); // 左移，相当于乘以对应的 2 的幂
                    value=ir.emit(out,"or i32 "+a+", "+c); // 合并 a 和 c 中为 1 的位
                } // 这个分支到这里结束
                String sense=cmp.group(1).equals("eq")?"ule":"ugt"; // 比较方式与 “eq” 相同时取 “ule”，否则取 “ugt”
                out.add(name+" = icmp "+sense+" i32 "+value+", "+(hi-lo)); // 按原来的比较方式生成新的判断结果
            } // 对 line 的处理结束，继续看下一项
            b.lines=out; // 把整理后的指令写回 b 块
        } // 对 b 的处理结束，继续看下一项
    } // remainderTests 处理完毕

    void oneCorrection(Collection<BasicBlock> blocks,Map<String,Span> known) { // 这里看的是连续取余的一条计算链，只有中间值没有被其他地方使用才能一起改
        Map<String,Integer> uses=new LinkedHashMap<>(); // 建表记录每个结果被使用的次数
        for (BasicBlock b:blocks) for (String line:b.lines) { // 逐块逐行检查函数里的指令
            int at=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            Matcher m=REGISTER.matcher(at<0?line:line.substring(at+3)); // 准备找出这段文字里所有以 % 开头的名字
            while (m.find()) uses.merge(m.group(),1,Integer::sum); // 在这条指令里继续查找寄存器名
        } // 对 line 的处理结束，继续看下一项
        for (BasicBlock b:blocks) { // 逐块查找可以合在一起算的表达式
            if (b.lines.size()<4*2) continue; // 如果 b 的指令数小于 4*2，就跳过这一项
            Map<String,String> defs=new LinkedHashMap<>(); // 建表记录每个名字对应的定义
            for (String line:b.lines) { // 逐行检查 b 的指令
                int at=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
                if (at>0) defs.put(line.substring(0,at),line.substring(at+3)); // 若 at 大于 0，就按结果名记住生成它的指令，方便稍后反查
            } // 对 line 的处理结束，继续看下一项
            Set<String> taken=new HashSet<>(); // 用集合记录已经选用的项
            Map<String,List<String>> replacements=new LinkedHashMap<>(); // 建表记录替换关系
            for (int j=b.lines.size()-1;j>=0;j--) { // 用 j 从后往前检查，先看后面的结果再找前面的来源
                String line=b.lines.get(j); // 取出 b 的指令中下标为 j 的那一行
                int at=line.indexOf(" = srem i32 "); // 查找“= srem i32”首次出现的位置
                if (at<1) continue; // 如果 at 小于 1，就跳过这一项
                String out=line.substring(0,at); // 取等号左侧定义的结果名
                if (taken.contains(out)) continue; // 如果 taken 中有 out，就跳过这一项
                Matcher rem=BINARY.matcher(line.substring(at+3)); // 按整数二元运算的格式匹配，提取运算符和左右两项
                if (!rem.matches()) continue; // 如果没有匹配到整数二元运算，就跳过这一项
                Integer d=constant(rem.group(3)); // 检查右操作数能否直接读成整数常量
                if (d==null || d<3) continue; // 如果 d 还没确定或 d 小于 3，就跳过这一项
                String x=out; // 把 out 作为当前的 x
                List<String> terms=new ArrayList<>(),chain=new ArrayList<>(); // 分别记录参与计算的各项、相互依赖的运算
                long width=0; // 把每批处理的项数设为 0
                while (terms.size()<16) { // 只要参与计算的各项的数量小于 16 就继续下一步
                    Matcher r=BINARY.matcher(defs.getOrDefault(x,"")); // 按整数二元运算的格式匹配，提取运算符和左右两项
                    if (!r.matches() || !r.group(1).equals("srem") || !r.group(3).equals(rem.group(3)) // 检查整数二元运算的格式和操作数
                            || uses.getOrDefault(r.group(2),0)!=1 || !x.equals(out) && uses.getOrDefault(x,0)!=1) break; // 退出这层循环，不再检查后面的项
                    Matcher a=BINARY.matcher(defs.getOrDefault(r.group(2),"")); // 按整数二元运算的格式匹配，提取运算符和左右两项
                    if (!a.matches() || !a.group(1).equals("add")) break; // 如果没有匹配到整数二元运算或操作不是 add，就停止这次查找
                    String u=a.group(2),v=a.group(3); // 从匹配结果中分别取出左操作数、右操作数
                    Span left=Span.get(known,u),right=Span.get(known,v); // 读出两边的取值区间，检查合并运算会不会越界
                    if (left.magnitude()>=d || right.magnitude()>=d) break; // 如果 left 的最大绝对值至少为 d 或 right 的最大绝对值至少为 d，就停止这次查找
                    if (left.magnitude()<right.magnitude()) { String swap=u;u=v;v=swap; } // left 的最大绝对值小于 right 的最大绝对值时，把 u 作为当前的 swap，把 v 改为 swap
                    width+=Math.min(left.magnitude(),right.magnitude()); // 累加到 width
                    if (width>=d || width+d>Integer.MAX_VALUE) break; // 如果 width 至少为 d 或 width+d 大于整数上限，就停止这次查找
                    terms.add(v); // 把 v 加入 terms
                    chain.add(x);chain.add(r.group(2)); // 把 x 加入 chain
                    x=u; // 把 u 作为当前的 x
                } // 重新检查循环条件，决定是否继续
                if (terms.size()<4) continue; // 如果参与计算的各项的数量小于 4，就跳过这一项
                taken.addAll(chain); // 将相互依赖的运算一起加入 taken
                Collections.reverse(terms); // 刚才是倒着找的，把各项翻回原来的计算顺序
                List<String> code=new ArrayList<>(); // 准备存放将要生成的指令
                String neg=ir.emit(code,"icmp slt i32 "+x+", 0"); // 判断 x 是否小于 0
                String shift=ir.emit(code,"select i1 "+neg+", i32 "+(d-1)+", i32 "+(-d)); // 用 select 根据条件取值，结果记作 shift
                String r=ir.emit(code,"add i32 "+x+", "+shift); // 让 x 加上 shift
                String sign=ir.emit(code,"ashr i32 "+x+", 31"); // 将符号位铺满，负数得到全 1，其他数得到 0
                List<String> flags=new ArrayList<>(); // 准备存放各项判断的结果
                for (String t:terms) { // 从参与计算的各项中逐个取出 t
                    r=ir.emit(code,"add i32 "+r+", "+t); // 让 r 加上 t
                    flags.add(ir.emit(code,"xor i32 "+sign+", "+r)); // 找出 sign 和 r 不同的位
                } // 对 t 的处理结束，继续看下一项
                String match=ir.recurrences.reducePairs(code,"and i32",flags); // 成对合并各项，形成树形归约
                String crossed=ir.emit(code,"icmp sge i32 "+match+", 0"); // 判断 match 是否大于等于 0
                String offset=ir.emit(code,"select i1 "+crossed+", i32 "+sign+", i32 "+shift); // crossed 为真时取 sign，否则取 shift
                code.add(out+" = sub i32 "+r+", "+offset); // 计算 r 减 offset
                replacements.put(out,code); // 登记替换关系，后面用 code 代替 out
            } // 本轮处理完，更新 j 再检查循环条件
            if (taken.isEmpty()) continue; // 如果已经选用的项为空，就跳过这一项
            List<String> lines=new ArrayList<>(); // 准备存放指令文本
            for (String line:b.lines) { // 逐行检查 b 的指令
                int at=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
                String name=at<0?"":line.substring(0,at); // 按“这行没有定义新值”的判断结果选择结果名的取值
                if (replacements.containsKey(name)) lines.addAll(replacements.get(name)); // 若 replacements 中有 name，就将选中的内容一起加入 lines
                else if (!taken.contains(name)) lines.add(line); // 若 taken 中没有 name，就把这条指令原样加入新列表
            } // 对 line 的处理结束，继续看下一项
            b.lines=lines; // 把整理后的指令写回 b 块
        } // 对 b 的处理结束，继续看下一项
    } // oneCorrection 处理完毕

    void combineRemainders(Collection<BasicBlock> blocks,Map<String,Span> known) { // 结合值域合并相互关联的取余操作
        Map<String,Integer> uses=new LinkedHashMap<>(); // 建表记录每个结果被使用的次数
        for (BasicBlock block:blocks) for (String line:block.lines) { // 逐块逐行检查函数里的指令
            int eq=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            Matcher m=REGISTER.matcher(eq<0?line:line.substring(eq+3)); // 准备找出这段文字里所有以 % 开头的名字
            while (m.find()) uses.merge(m.group(),1,Integer::sum); // 在这条指令里继续查找寄存器名
        } // 对 line 的处理结束，继续看下一项
        for (BasicBlock block:blocks) { // 逐块查找取余结果后面只使用一次的情况
            Map<String,Integer> consumer=new LinkedHashMap<>(); // 建表记录使用该结果的指令
            for (int i=0;i<block.lines.size();i++) { // 用 i 逐项遍历当前块的指令
                String line=block.lines.get(i); // 取出当前块的指令中下标为 i 的那一行
                int eq=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
                if (eq<0) continue; // 没有等号就没有新的定义，继续看下一条
                Matcher m=REGISTER.matcher(line.substring(eq+3)); // 准备找出这段文字里所有以 % 开头的名字
                while (m.find()) if (uses.getOrDefault(m.group(),0)==1) consumer.put(m.group(),i); // 在这条指令里继续查找寄存器名
            } // 本轮处理完，更新 i 再检查循环条件
            for (int i=0;i<block.lines.size();i++) { // 用 i 逐项遍历当前块的指令
                String line=block.lines.get(i); // 取出当前块的指令中下标为 i 的那一行
                int at=line.indexOf(" = srem i32 "); // 查找“= srem i32”首次出现的位置
                if (at<0) continue; // 没有等号就没有新的定义，继续看下一条
                Matcher rem=BINARY.matcher(line.substring(at+3)); // 按整数二元运算的格式匹配，提取运算符和左右两项
                if (!rem.matches() || constant(rem.group(3))==null) continue; // 如果没有匹配到整数二元运算或解析出的整数还没确定时，跳过这一项
                String src=rem.group(2), dst=line.substring(0,at), value=dst; // 分别记住原数、余数结果名和当前追踪的值
                Span range=Span.get(known,src); // 查询 known 的范围，常量本身就是上下界
                boolean positive=range.lo()>=0; // 判断 range 的下界至少为 0
                if (!positive && range.hi()>0) continue; // 如果还不能确定结果非负且 range 的上界大于 0，就跳过这一项
                Map<String,Span> enlarged=new LinkedHashMap<>(); // 建表记录放宽后的范围
                enlarged.put(dst,range); // 记下放宽后的范围，按 dst 查找
                int pos=i; // 把 i 作为位置
                while (consumer.getOrDefault(value,-1)>pos) { // 只要唯一的使用者还在本条之后，就沿着这条关系向后找
                    pos=consumer.get(value); // 查找使用该结果的指令，用 value 定位
                    String next=block.lines.get(pos); // 取出当前块的指令中下标为 pos 的那一行
                    int eq=next.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
                    Matcher op=BINARY.matcher(next.substring(eq+3)); // 按整数二元运算的格式匹配，提取运算符和左右两项
                    if (!op.matches()) break; // 如果没有匹配到整数二元运算，就停止这次查找
                    String kind=op.group(1), a=op.group(2), b=op.group(3); // 从匹配结果中分别取出运算符、左操作数、右操作数
                    if (kind.equals("srem") && a.equals(value) && b.equals(rem.group(3))) { // 这里处理操作是 srem 且 a 与 value 相同且 b 与右操作数相同的情况
                        block.lines.set(i,dst+" = add i32 "+src+", 0"); // 加零让值保持不变，同时保留原来的结果名
                        known.putAll(enlarged); // 把 enlarged 合并进 known
                        break; // 退出这层循环，不再检查后面的项
                    } // 这个分支到这里结束
                    Span other=Span.get(known,value.equals(a)?b:a); // 查询 known 的范围，常量本身就是上下界
                    if (kind.equals("add") && (positive?other.lo()>=0:other.hi()<=0)) // 检查取值范围和符号限制
                        range=Span.of(range.lo()+other.lo(),range.hi()+other.hi()); // 构造区间，超出 i32 可表示范围时退回全域
                    else if (kind.equals("mul") && other.lo()>=0) range=range.product(other); // 若操作是 mul 且 other 的下界至少为 0，就根据四个端点乘积保守估计乘法范围
                    else if (kind.equals("shl") && value.equals(a) && other.lo()==other.hi() && other.lo()>=0 && other.lo()<32) // 检查取值范围和符号限制
                        range=Span.of(range.lo()<<other.lo(),range.hi()<<other.lo()); // 构造区间，超出 i32 可表示范围时退回全域
                    else break; // 退出这层循环，不再检查后面的项
                    if (range.equals(Span.FULL)) break; // 如果 range 与 Span.FULL 相同，就停止这次查找
                    value=next.substring(0,eq); // 取等号左侧定义的结果名
                    enlarged.put(value,range); // 记下放宽后的范围，按 value 查找
                } // 重新检查循环条件，决定是否继续
            } // 本轮处理完，更新 i 再检查循环条件
        } // 对 block 的处理结束，继续看下一项
    } // combineRemainders 处理完毕

    private static final class WeightedSum { // 将算术表达式整理为带权项与常量偏移
        final Map<String,Long> factors=new LinkedHashMap<>(); // 建表记录各项的倍率
        long bias; // 汇总表达式里不依赖变量的常数部分
        int multiplications; // 统计拆开表达式时遇到了多少次乘法
        boolean collect(String value,long factor,Map<String,String> expressions,Map<String,Span> known,int depth) { // 递归收集可用的项，并限制深度和项数
            Integer literal=constant(value); // 检查 value 能否直接读成整数常量
            if (literal!=null) {bias+=factor*literal;return literal>=0;} // literal 已经有值时，累加到 bias，返回 literal>=0
            if (!value.startsWith("%") || depth>5 || factors.size()>3) return false; // 如果 value 不是局部名字或 depth 大于 5 或各项的倍率的数量大于 3，就返回假
            Matcher op=BINARY.matcher(expressions.getOrDefault(value,"")); // 按整数二元运算的格式匹配，提取运算符和左右两项
            if (op.matches()) { // 匹配到整数二元运算时进入这个分支
                String x=op.group(2), y=op.group(3); // 从匹配结果中分别取出左操作数、右操作数
                Span a=Span.get(known,x), b=Span.get(known,y); // 看左右两项各能取到多大，判断拆开是否安全
                if (a.lo()>=0 && b.lo()>=0) { // 这里处理 a 的下界至少为 0 且 b 的下界至少为 0 的情况
                    if (op.group(1).equals("add") && a.hi()+b.hi()<=Integer.MAX_VALUE) // 两项上界相加不会溢出时，才继续拆开这个加法
                        return collect(x,factor,expressions,known,depth+1) // 判断 collect 的检查通过且 collect 的检查通过
                                && collect(y,factor,expressions,known,depth+1); // 左边已经处理成功，右边也必须能按同一倍数拆开
                    if (op.group(1).equals("mul") && a.hi()*b.hi()<=Integer.MAX_VALUE) { // 这里处理操作是 mul 且 a.hi()*b.hi() 不超过整数上限的情况
                        Integer u=constant(x), v=constant(y); // 分别尝试把这几个操作数解析成常量，不能确定时保留 null
                        if (u!=null || v!=null) { // 这里处理 u 已经有值或 v 已经有值的情况
                            multiplications++; // 把 multiplications 加一
                            return collect(u==null?x:y,factor*(u==null?v:u),expressions,known,depth+1); // 递归收集可用的项，并限制深度和项数
                        } // 上面的情况会直接返回，其余情况继续往下判断
                    } // 这个分支到这里结束
                } // 这个分支到这里结束
            } // 这一类指令的匹配处理完成
            factors.merge(value,factor,Long::sum); // 更新 factors 中的记录，同一个键的结果需要合并
            return true; // 返回真，表示这个条件成立
        } // collect 处理完毕
    } // WeightedSum 的定义到这里结束

    private String fractionalProduct(List<String> result,String x,long reciprocal, // 将可拆分的输入与倒数相乘并合并各项
                                     Map<String,String> expressions,Map<String,Span> known) { // 用 expressions 回查计算式，用 known 检查各项的范围
        WeightedSum sum=new WeightedSum(); // 将算术表达式整理为带权项与常量偏移
        if (sum.collect(x,reciprocal,expressions,known,0) && sum.multiplications>0 // 检查数量和结构限制
                && !sum.factors.isEmpty() && sum.factors.size()<=3) { // 至少要有一个变量项，超过三个就不再拆，避免生成太多指令
            String total=null; // 暂时还没有找到总量
            for (var entry:sum.factors.entrySet()) { // 逐项取出 sum.factors 里的键和对应的值
                String wide=ir.emit(result,"zext i32 "+entry.getKey()+" to i64"); // 高位补零，将值扩到更宽的类型
                String product=ir.emit(result,"mul i64 "+wide+", "+entry.getValue()); // 计算 wide 乘 entry.getValue()，结果记作 product
                total=total==null?product:ir.emit(result,"add i64 "+total+", "+product); // 根据条件决定是否让 total 加上 product
            } // 对 entry 的处理结束，继续看下一项
            if (sum.bias!=0) total=ir.emit(result,"add i64 "+total+", "+sum.bias); // 若 sum.bias 不为零，就把两项加起来，结果记作 total
            return total; // 返回合计结果
        } // 上面的情况会直接返回，其余情况继续往下判断
        String wide=ir.emit(result,"zext i32 "+x+" to i64"); // 高位补零，把 x 从 i32 转为 i64
        return ir.emit(result,"mul i64 "+wide+", "+reciprocal); // 让 wide 乘以 reciprocal，返回结果名
    } // fractionalProduct 处理完毕

    private record LinearInput(String source,long scale,long bias) {} // 表示由一个源值线性变换得到的输入
    private LinearInput linearInput(String x,Map<String,String> expr,Map<String,Span> known) { // 从表达式中提取来源、倍率和偏移
        String v=x; // 把 x 作为当前的 v
        long scale=1,bias=0; // 一开始把输入当作自身乘 1 再加 0
        for (int i=0;i<5;i++) { // 从 0 开始，用 i 依次处理 5 项
            Matcher op=BINARY.matcher(expr.getOrDefault(v,"")); // 按整数二元运算的格式匹配，提取运算符和左右两项
            if (!op.matches()) break; // 如果没有匹配到整数二元运算，就停止这次查找
            Integer k=constant(op.group(3)); // 检查右操作数能否直接读成整数常量
            if (k==null) break; // k 还没确定时，停止这次查找
            long a=scale,b=bias; // 暂存当前的倍数和偏移，方便把下一层运算并进来
            if (op.group(1).equals("add")) b+=scale*k; // 若操作是 add，就累加到 b
            else if (op.group(1).equals("sub")) b-=scale*k; // 若操作是 sub，就扣减 b
            else if (op.group(1).equals("mul") && k>0) a*=k; // 若操作是 mul 且 k 大于 0，就把当前因子乘进 a
            else if (op.group(1).equals("shl") && k>=0 && k<=30) a<<=k; // 如果操作是 shl 且 k 至少为 0 且 k 不超过 30，就左移，扩大 a
            else break; // 退出这层循环，不再检查后面的项
            if (a>Integer.MAX_VALUE || Math.abs(b)>Integer.MAX_VALUE) break; // 如果 a 大于整数上限或 Math.abs(b) 大于整数上限，就停止这次查找
            Span input=Span.get(known,op.group(2)); // 查询 known 的范围，常量本身就是上下界
            if (a*input.lo()+b<Integer.MIN_VALUE || a*input.hi()+b>Integer.MAX_VALUE) break; // 检查结果是否会超出整数范围，满足条件时停止这次查找
            scale=a; // 把 a 作为缩放倍数
            bias=b; // 把 b 作为偏移常量
            v=op.group(2); // 从匹配结果中取出左操作数
        } // 本轮处理完，更新 i 再检查循环条件
        return new LinearInput(v,scale,bias); // 把各项信息合成 LinearInput 返回
    } // linearInput 处理完毕

    private record Fraction(int slope,int intercept) {} // 存放定点线性计算的斜率与截距

    private Fraction affineFraction(LinearInput f,Span domain,long d) { // 为给定定义域求出可用的定点线性系数
        if (f.scale<=1) return null; // 如果 f.scale 不超过 1，就返回 null
        final long unit=1L<<32; // 把 1L 左移 32 位
        long j=-Math.floorDiv(f.bias,f.scale),x0=j*f.scale+f.bias; // 找到一次式从负变为非负的第一个整数位置，算出该处的值
        long m=(unit*f.scale+d-1)/d,z=(unit*x0+d-1)/d; // 分别放大斜率和起点值，除以 d 后向上取整
        long e=m*d-unit*f.scale,h=z*d-unit*x0; // 乘回 d 再减去原值，测出两次取整各自多算了多少
        if (e<=h) { m++; e+=d; } // e 不超过 h 时，把 m 加一，累加到 e
        if (domain.hi()-j>(unit-1-h)/e || j-domain.lo()>(unit-1+h)/e) return null; // 检查取值范围和符号限制，有一项不合要求就返回 null
        return new Fraction((int)m,(int)z-(int)m*(int)j); // 把各项信息合成 Fraction 返回
    } // affineFraction 处理完毕

    private boolean narrowRemainder(List<String> out,String name,String x,long d,Span range, // 在受限的输入范围内用较窄的计算求余
                                    Map<String,String> expr,Map<String,Span> known) { // 从 expr 查输入的来源，从 known 查能保证的数值范围
        long unit=1L<<32, magic=(unit-1)/d+1, error=magic*d-unit; // 把倒数按 2 的 32 次方放大，算出整数近似带来的误差
        if (error==0) return false; // 如果 error 为零，就返回假
        Matcher prior=BINARY.matcher(expr.getOrDefault(x,"")); // 按整数二元运算的格式匹配，提取运算符和左右两项
        if (prior.matches()) { // 匹配到整数二元运算，接着检查它的操作数
            if (prior.group(1).equals("sdiv")) return false; // 如果操作是 sdiv，就返回假
            if (prior.group(1).equals("srem")) { // 这里处理操作是 srem 的情况
                Integer divisor=constant(prior.group(3)); // 试着取得常量除数，不能确定就返回 null
                Span input=Span.get(known,prior.group(2)); // 查询 known 的范围，常量本身就是上下界
                if (divisor!=null && input.lo()>=0 && input.hi()<2L*Math.abs((long)divisor)) return false; // 检查取值范围和符号限制，满足条件时返回假
            } // 这个分支到这里结束
        } // 这一类指令的匹配处理完成
        LinearInput form=linearInput(x,expr,known); // 从表达式中提取来源、倍率和偏移
        boolean need=range.magnitude()*error>=unit; // 输入越大误差也会放大，判断普通乘法公式是否已经不够精确
        Fraction direct=need?affineFraction(form,Span.get(known,form.source),d):null; // 为给定定义域求出可用的定点线性系数，条件不符就留空
        int slope,intercept; // 准备把计算写成原变量乘 slope 再加 intercept
        if (direct!=null) { // 这里处理 direct 已经有值的情况
            slope=direct.slope; // 取出 direct.slope，作为 slope
            intercept=direct.intercept; // 取出 direct.intercept，作为 intercept
        } else { // 没有可用的专门公式时，再检查通用公式能否保证精度
            if (need) return false; // 如果标记 need 为真，就返回假
            if (form.scale<=1 || !sharedFactor(expr,known,x,form,d)) form=new LinearInput(x,1,0); // 如果别处不能共用这个乘积，就直接对当前输入做计算
            slope=(int)(magic*form.scale); // 用 magic 乘以 form.scale
            intercept=(int)(magic*form.bias); // 用 magic 乘以 form.bias
        } // 这个分支到这里结束
        String low=ir.emit(out,"mul i32 "+form.source+", "+slope); // 计算 form.source 乘 slope，结果记作 low
        if (intercept!=0) low=ir.emit(out,"add i32 "+low+", "+intercept); // 若 intercept 不为零，就让 low 加上 intercept
        String fraction=ir.emit(out,"zext i32 "+low+" to i64"); // 高位补零，把 low 从 i32 转为 i64
        String scaled=ir.emit(out,"mul i64 "+fraction+", "+d); // 让 fraction 乘以 d
        String high=ir.emit(out,"lshr i64 "+scaled+", 32"); // 把 scaled 右移 32 位，高位补零
        if (range.lo()>=0) out.add(name+" = trunc i64 "+high+" to i32"); // 若 range 的下界至少为 0，就截去高位，只保留目标类型容得下的低位
        else { // 被除数可能为负，余数还要按它的符号修正
            String rem=ir.emit(out,"trunc i64 "+high+" to i32"); // 只保留低位，把 high 从 i64 转为 i32
            String bias; // 准备计算负数需要补上的差值
            if (form.bias==0 || direct!=null && form.bias>0 && form.bias<form.scale) { // 检查所需信息是否齐全
                String sign=ir.emit(out,"ashr i32 "+form.source+", 31"); // 将符号位铺满，负数得到全 1，其他数得到 0
                bias=ir.emit(out,"and i32 "+sign+", "+(1-d)); // 按位与留下两边共同为 1 的位，结果记作 bias
            } else { // 偏移也会改变正负时，要按整个表达式过零的位置判断
                String sign=ir.emit(out,"icmp slt i32 "+form.source+", "+(-Math.floorDiv(form.bias,form.scale))); // 判断左边是否小于右边
                bias=ir.emit(out,"select i1 "+sign+", i32 "+(1-d)+", i32 0"); // 用 select 根据条件取值，结果记作 bias
            } // 这个分支到这里结束
            out.add(name+" = add i32 "+rem+", "+bias); // 计算 rem 加 bias
        } // 这个分支到这里结束
        return true; // 返回真，表示这个条件成立
    } // narrowRemainder 处理完毕

    private boolean sharedFactor(Map<String,String> expr,Map<String,Span> known,String x,LinearInput form,long d) { // 查询其他取余式能否共用相同因子
        if (expr.size()>320) return false; // 如果已知表达式的数量大于 320，就返回假
        for (String rhs:expr.values()) { // 逐个取出 expr 里保存的内容
            if (!rhs.startsWith("srem i32 ")) continue; // 如果 rhs 不以“srem i32”开头，就跳过这一项
            Matcher other=BINARY.matcher(rhs); // 按整数二元运算的格式匹配，提取运算符和左右两项
            if (!other.matches() || x.equals(other.group(2))) continue; // 如果没有匹配到整数二元运算或 x 与左操作数相同，就跳过这一项
            Integer divisor=constant(other.group(3)); // 试着取得常量除数，不能确定就返回 null
            if (divisor==null || Math.abs(divisor.longValue())!=d) continue; // 检查除数及取值范围，有一项不合要求就跳到下一轮
            LinearInput input=linearInput(other.group(2),expr,known); // 从表达式中提取来源、倍率和偏移
            if (form.scale==input.scale && form.source.equals(input.source)) return true; // 两次取余的原变量和倍数相同，就有机会复用同一个乘积
        } // 对 rhs 的处理结束，继续看下一项
        return false; // 返回假，表示这个条件不成立
    } // sharedFactor 处理完毕

    private String halfOf(List<String> code,String x,int add,Map<String,String> defs) { // 负数除法要向零截断。-7 除以 2 应得 -3，直接右移一位却会得到 -4
        Matcher first=BINARY.matcher(defs.getOrDefault(x,"")); // 按整数二元运算的格式匹配，提取运算符和左右两项
        if (add!=0 && first.matches() && first.group(1).equals("add")) { // 这里处理 add 不为零且匹配到整数二元运算且操作是 add 的情况
            String v=ir.emit(code,"add i32 "+first.group(2)+", "+add); // 把两项加起来，结果记作 v
            x=ir.emit(code,"add i32 "+v+", "+first.group(3)); // 把两项加起来，结果记作 x
        } else if (add!=0) x=ir.emit(code,"add i32 "+x+", "+add); // 若 add 不为零，就让 x 加上 add
        String sign=ir.emit(code,"lshr i32 "+x+", 31"); // 把 x 右移 31 位，高位补零
        String adjusted=ir.emit(code,"add i32 "+x+", "+sign); // 让 x 加上 sign
        return ir.emit(code,"ashr i32 "+adjusted+", 1"); // 把 adjusted 右移 1 位，保留符号，返回结果名
    } // halfOf 处理完毕

    private boolean selectHalf(List<String> code,String dest,String x,Map<String,String> defs) { // 对选择表达式的候选值分别生成除二运算
        int offset=0; // 把偏移量设为 0
        Matcher add=BINARY.matcher(defs.getOrDefault(x,"")); // 按整数二元运算的格式匹配，提取运算符和左右两项
        if (add.matches() && add.group(1).equals("add") && constant(add.group(3))!=null) { // 这里处理匹配到整数二元运算且操作是 add 且解析出的整数已经有值的情况
            x=add.group(2); // 从匹配结果中取出左操作数
            offset=constant(add.group(3)); // 检查右操作数能否直接读成整数常量
        } // 这个分支到这里结束
        Matcher pick=CHOICE.matcher(defs.getOrDefault(x,"")); // 尝试匹配整数 select
        if (!pick.matches()) return false; // 如果没有匹配到整数 select，就返回假
        String yes=halfOf(code,pick.group(2),offset,defs); // 加入符号修正，生成向零截断的除二运算
        String no=halfOf(code,pick.group(3),offset,defs); // 加入符号修正，生成向零截断的除二运算
        code.add(dest+" = select i1 "+pick.group(1)+", i32 "+yes+", i32 "+no); // 用 select 根据条件选出要保留的值
        return true; // 返回真，表示这个条件成立
    } // selectHalf 处理完毕

    private Span underOrder(Map<String,String> expressions,String amount,Matcher cmp,boolean take, // 在指定比较结果成立时推导被除数的界
                            String state,Map<String,Span> known) { // state 指出正在更新的变量，known 提供推导过的取值范围
        Matcher sum=BINARY.matcher(expressions.getOrDefault(amount,"")); // 按整数二元运算的格式匹配，提取运算符和左右两项
        if (!sum.matches()) return null; // 如果没有匹配到整数二元运算，就返回 null
        long bias=0; // 把偏移常量设为 0
        Integer k=constant(sum.group(3)); // 检查右操作数能否直接读成整数常量
        if (k!=null) { // 这里处理 k 已经有值的情况
            if (sum.group(1).equals("add")) bias=k; // 若操作是 add，就把 k 作为偏移常量
            else if (sum.group(1).equals("sub")) bias=-(long)k; // 若操作是 sub，就把偏移常量设为 -(long)k
            else return null; // 没有找到合适的结果，交给调用者尝试其他办法
            sum=BINARY.matcher(expressions.getOrDefault(sum.group(2),"")); // 按整数二元运算的格式匹配，提取运算符和左右两项
            if (!sum.matches()) return null; // 如果没有匹配到整数二元运算，就返回 null
        } // 这个分支到这里结束
        boolean firstSmall=cmp.group(1).startsWith("sl")==take; // 结合比较方向和选中哪一边，判断第一项是不是较小值
        String low=cmp.group(firstSmall?2:3),high=cmp.group(firstSmall?3:2); // 从匹配结果中分别取出 cmp 匹配的内容、cmp 匹配的内容
        boolean direct=low.equals(sum.group(2)) && high.equals(sum.group(3)); // 判断 low 与左操作数相同且 high 与右操作数相同
        if (!direct && !(high.equals(sum.group(2)) && low.equals(sum.group(3)))) return null; // 检查匹配到的操作数是否符合要求，满足条件时不再尝试，返回 null
        int gap=cmp.group(1).endsWith("t")==take?1:0; // 根据条件在 1 和 0 中选一个
        Span a=Span.get(known,low), b=Span.get(known,high); // 查较小项和较大项各自可能落在哪个范围
        long smallest=low.equals(state)?Math.max(0,a.lo()):a.lo(); // 按“low 与 state 相同”的判断结果选择 smallest 的取值
        long greatest=b.hi(); // 取这个范围的上界
        long minHigh=Math.max(smallest+gap,high.equals(state)?Math.max(0,b.lo()):b.lo()); // 取较大值，结果记作 minHigh
        long maxLow=Math.min(greatest-gap,a.hi()); // 取较小值，结果记作 maxLow
        if (smallest>maxLow || minHigh>greatest) return null; // 出现“smallest 大于 maxLow”等情况之一就不再尝试，返回 null
        long lo,hi; // 准备推导新结果的最小值和最大值
        if (sum.group(1).equals("add")) { // 这里处理操作是 add 的情况
            lo=smallest+minHigh; // 用 smallest 加上 minHigh
            hi=greatest+maxLow; // 用 greatest 加上 maxLow
        } else if (sum.group(1).equals("sub")) { // 这里处理操作是 sub 的情况
            long minDifference=Math.max(gap,minHigh-maxLow); // 取较大值，结果记作 minDifference
            if (direct) { lo=smallest-greatest; hi=-minDifference; } // 标记 direct 为真时，把 lo 改为 smallest-greatest
            else { lo=minDifference; hi=greatest-smallest; } // 把 minDifference 作为下界
        } else return null; // 没有找到合适的结果，交给调用者尝试其他办法
        return lo+bias<0 || hi+bias>Integer.MAX_VALUE?null:new Span(lo+bias,hi+bias); // 用 lo+bias 和 hi+bias 确定范围两端，条件不符就留空
    } // underOrder 处理完毕

    private Map<String,Span> conditionalDividends(Collection<BasicBlock> blocks,Map<String,Span> known) { // 找出受条件约束的被除数并细化区间
        Map<String,Span> answers=new LinkedHashMap<>(); // 建表记录已有结果
        Map<String,Integer> uses=new LinkedHashMap<>(); // 建表记录每个结果被使用的次数
        for (BasicBlock block:blocks) for (String line:block.lines) { // 逐块逐行检查函数里的指令
            int at=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            Matcher use=REGISTER.matcher(at<0?line:line.substring(at+3)); // 准备找出这段文字里所有以 % 开头的名字
            while (use.find()) uses.merge(use.group(),1,Integer::sum); // 在这条指令里继续查找寄存器名
        } // 对 line 的处理结束，继续看下一项
        for (BasicBlock body:blocks) { // 把每个基本块当作可能的循环体来检查
            if (body.predecessors.size()!=1 || body.lines.size()>500) continue; // 如果循环体的前驱并非恰好 1 个或循环体有超过 500 条指令，就跳过这一项
            BasicBlock head=body.predecessors.get(0); // 取出第一个前驱，检查从哪里进入当前块
            if (head==body || head.predecessors.size()!=2 || !head.predecessors.contains(body) // 检查块的前驱和跳转关系
                    || !terminator(body).equals("br label %"+head.name)) continue; // 跳过本轮剩下的代码，继续下一轮
            BasicBlock before=head.predecessors.get(head.predecessors.get(0)==body?1:0); // 取出对应的前驱，检查从哪里进入当前块
            if (before==head) continue; // 如果 before 等于 head，就跳过这一项
            Map<String,String> defs=new LinkedHashMap<>(); // 建表记录每个名字对应的定义
            for (String line:body.lines) { // 逐行检查循环体的指令
                int at=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
                if (at>0) defs.put(line.substring(0,at),line.substring(at+3)); // 若 at 大于 0，就按结果名记住生成它的指令，方便稍后反查
            } // 对 line 的处理结束，继续看下一项
            for (String phi:head.lines) { // 逐行检查循环头的指令
                int at=phi.indexOf(" = phi i32 "); // 查找“= phi i32”首次出现的位置
                if (at<0) break; // 如果这行没有定义新值，就停止这次查找
                String seed=edgeValue(phi,before.name),last=edgeValue(phi,body.name); // 分开读取循环入口提供的初值和每轮结束送回的值
                if (seed==null || Span.get(known,seed).lo()<0 || !defs.getOrDefault(last,"").startsWith("select i1 ")) continue; // 检查取值范围和符号限制，有一项不合要求就跳到下一轮
                String state=phi.substring(0,at); // 取等号左侧定义的结果名
                Map<String,Span> assumed=new LinkedHashMap<>(); // 建表记录当前条件下成立的假设
                steps: for (var line:defs.entrySet()) { // 逐项取出 defs 里的键和对应的值
                    Matcher pick=CHOICE.matcher(line.getValue()); // 尝试匹配整数 select
                    if (!pick.matches()) continue; // 如果没有匹配到整数 select，就跳过这一项
                    Matcher cmp=COMPARE.matcher(defs.getOrDefault(pick.group(1),"")); // 尝试提取比较方式和左右两个操作数
                    if (!cmp.matches() || !cmp.group(1).startsWith("s") // 检查整数比较的格式和操作数
                            || !state.equals(cmp.group(2)) && !state.equals(cmp.group(3))) continue; // 跳过本轮剩下的代码，继续下一轮
                    Map<String,Span> local=new LinkedHashMap<>(); // 用 local 保存对应关系，保留插入顺序
                    for (int arm=2;arm<=3;arm++) { // 循环变量 arm 从 2 开始，arm 不超过 3 时继续
                        String value=pick.group(arm); // 从匹配结果中取出 pick 匹配的内容
                        Matcher rem=BINARY.matcher(defs.getOrDefault(value,"")); // 按整数二元运算的格式匹配，提取运算符和左右两项
                        if (!rem.matches() || !rem.group(1).equals("srem") || constant(rem.group(3))==null // 检查整数二元运算的格式和操作数
                                || constant(rem.group(3))<=1) continue steps; // 跳过本轮剩下的代码，继续下一轮
                        Span range=underOrder(defs,rem.group(2),cmp,arm==2,state,known); // 在指定比较结果成立时推导被除数的界
                        if (range==null) continue steps; // range 还没确定时，跳过这一项
                        if (uses.getOrDefault(value,0)==1) local.put(value,range); // 检查结果是否还有其他用途，符合条件时把 value 对应的值更新为 range
                    } // 本轮处理完，更新 arm 再检查循环条件
                    assumed.putAll(local); // 把 local 合并进 assumed
                    state=line.getKey(); // 取出当前表项的键，定位对应的状态变量
                        if (state.equals(last)) { // 这里处理 state 与 last 相同的情况
                        answers.putAll(assumed); // 把 assumed 合并进 answers
                                break; // 退出这层循环，不再检查后面的项
                    } // 这个分支到这里结束
                } // 对 line 的处理结束，继续看下一项
            } // 对 phi 的处理结束，继续看下一项
        } // 对 body 的处理结束，继续看下一项
        return answers; // 返回已有结果
    } // conditionalDividends 处理完毕

    void lowerConstantDivision(Collection<BasicBlock> blocks, Map<String,Span> known) { // 按常量除数、用途和符号范围选择改写
        Map<String,Span> singleUse=conditionalDividends(blocks,known); // 找出受条件约束的被除数并细化区间
        for (BasicBlock block : blocks) { // 逐块处理除数是常量的整数除法和取余
            String nonnegative=nonnegativeOnEntry(block); // 分析入口条件是否足以证明值非负
            Map<String,String> expressions=new LinkedHashMap<>(); // 建表记录已算过的表达式及其结果
            for (String line:block.lines) { // 逐行检查当前块的指令
                int eq=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
                if (eq>=0) expressions.put(line.substring(0,eq),line.substring(eq+3)); // 若这行定义了新值，就记下已算过的表达式及其结果
            } // 对 line 的处理结束，继续看下一项
            boolean mixed=block.lines.stream().anyMatch(s->s.contains(" = load i32,") // 先看这个块里有没有从内存读取整数
                    || s.contains(" = call ") || s.startsWith("ret i32 ")) // 函数调用或返回整数也算这里关心的混合情况
                    || block.lines.stream().filter(s->s.contains(" = srem i32 ")) // 另外收集本块所有取余指令用到的除数
                    .map(s->s.substring(s.lastIndexOf(", ")+2)).distinct().limit(2).count()==2; // 发现两种不同除数就够了，无需再往后统计
            List<String> result = new ArrayList<>(); // 按原顺序收集结果，稍后统一返回或写回
            for (String line : block.lines) { // 逐行检查当前块的指令
                Matcher division = Pattern.compile("(%[A-Za-z0-9_]+) = (sdiv|srem) i32 ([^,]+), (-?[0-9]+)").matcher(line); // 只找整数除以常量或对常量取余的指令
                if (!division.matches()) { result.add(line); continue; } // 其他指令按原顺序保留
                Integer divisor = constant(division.group(4)); // 第四组是除数，把它从文本读成整数
                if (divisor == null || divisor == 0) { result.add(line); continue; } // 除数不确定或等于零时保留原指令，不能擅自算出一个结果
                String x = division.group(3); // 第三组就是被除数 x
                long magnitude = Math.abs((long) divisor); // 先转成 long 再取绝对值，这样最小的 i32 也不会溢出
                Span range=singleUse.getOrDefault(division.group(1),Span.get(known,x)); // 优先用这一次计算专有的范围，查不到再用 x 的一般范围
                if (x.equals(nonnegative) && range.hi()>=0) range=new Span(Math.max(0,range.lo()),range.hi()); // 已经知道 x 非负时，把下界至少提高到零
                boolean remainder=division.group(2).equals("srem"); // srem 表示求余数，sdiv 表示只需要商
                if (range.magnitude()<magnitude) { // 如果被除数的绝对值总比除数小，例如 3 除以 5
                    result.add(division.group(1)+" = add i32 "+(remainder?x:"0")+", 0"); // 此时商一定是 0，余数就是 x 自己，加零只是为了保留结果名
                    continue; // 这条除余已经被替代，直接处理下一条
                } // 这个分支到这里结束
                if (range.lo()<0 && magnitude>1 && magnitude<=Integer.MAX_VALUE // 这个分支专门处理可能为负的输入，并限制除数的绝对值
                        && range.magnitude()<2*magnitude && remainder) { // 绝对值不到除数的两倍，求余最多只需加减一次除数
                    String value=x; // 先把余数当作 x，只有绝对值够大时才需要修正
                    if (range.lo()<=-magnitude) { // 下界可能碰到负的除数绝对值，就要检查负数这一侧
                        String small=ir.emit(result,"icmp sle i32 "+x+", "+(-magnitude)); // 判断 x 是否小于或等于负的除数绝对值
                        String plus=ir.emit(result,"add i32 "+x+", "+magnitude); // 提前算好加一次除数绝对值的候选结果，例如 -7 加 5 得 -2
                        value=ir.emit(result,"select i1 "+small+", i32 "+plus+", i32 "+x); // 负数够小时选修正值，其余情况仍然使用 x
                    } // 这个分支到这里结束
                    if (range.hi()>=magnitude) { // 上界可能达到除数绝对值，就也要检查正数这一侧
                        String large=ir.emit(result,"icmp sge i32 "+x+", "+magnitude); // 判断 x 是否大到需要减去一次除数绝对值
                        String minus=ir.emit(result,"sub i32 "+x+", "+magnitude); // 算出正数一侧的候选余数，例如 7 减 5 得 2
                        value=ir.emit(result,"select i1 "+large+", i32 "+minus+", i32 "+value); // 只有达到正数界限才选择减法结果，否则保留前面选好的值
                    } // 这个分支到这里结束
                    result.add(division.group(1)+" = add i32 "+value+", 0"); // 沿用原来取余指令的结果名，后续引用无需修改
                    continue; // 两个方向都检查完了，这里不需要再生成一般的除法
                } // 这个分支到这里结束

                if (range.lo()>=0 && (magnitude & (magnitude-1))==0 && remainder) { // 检查数据的最大绝对值
                    result.add(division.group(1)+" = and i32 "+x+", "+(magnitude-1)); // 按位与留下两边共同为 1 的位
                    continue; // 跳过本轮剩下的代码，继续下一轮
                } // 这个分支到这里结束
                if (range.lo()>=0 && remainder) { // 这里处理 range 的下界至少为 0 且这里要求的是余数的情况
                    String value=x; // 把 x 作为当前值
                    boolean mersenne=(magnitude & (magnitude+1))==0 && range.hi()<=magnitude*magnitude; // 检查除数是否恰好比 2 的幂小一，以及输入范围是否适合折叠
                    if (range.hi()>=2*magnitude && mersenne) { // 这里处理 range 的上界至少为 2*magnitude 且标记 mersenne 为真的情况
                        String low=ir.emit(result,"and i32 "+x+", "+magnitude); // 保留 x 和 magnitude 中同时为 1 的位
                        String high=ir.emit(result,"lshr i32 "+x+", "+Long.numberOfTrailingZeros(magnitude+1)); // 逻辑右移，高位补零，结果记作 high
                        value=ir.emit(result,"add i32 "+low+", "+high); // 让 low 加上 high
                    } // 这个分支到这里结束
                    if (range.hi()<2*magnitude || mersenne) { // 这里处理 range 的上界小于 2*magnitude 或标记 mersenne 为真的情况
                        String large=ir.emit(result,"icmp uge i32 "+value+", "+magnitude); // 按无符号数判断 value 是否大于等于 magnitude
                        String reduced=ir.emit(result,"sub i32 "+value+", "+magnitude); // 用 value 减去 magnitude
                        result.add(division.group(1)+" = select i1 "+large+", i32 "+reduced+", i32 "+value); // 用 select 根据条件选出要保留的值
                        continue; // 跳过本轮剩下的代码，继续下一轮
                    } // 这个分支到这里结束
                    String occurrence=" = sdiv i32 "+x+", "+division.group(4); // 把结果名和右侧计算拼成一条新的 IR 指令
                    if (block.lines.stream().noneMatch(s->s.endsWith(occurrence))) { // 同一组数没人在求商时，可以只为求余生成指令
                        if (narrowRemainder(result,division.group(1),x,magnitude,range,expressions,known)) continue; // 如果 narrowRemainder 的检查通过，就跳过这一项
                        long reciprocal=Long.divideUnsigned(-1L,magnitude)+1; // 把倒数放大到 64 位精度，供后面的整数乘法使用
                        String low=fractionalProduct(result,x,reciprocal,expressions,known); // 将可拆分的输入与倒数相乘并合并各项
                        String fraction=ir.emit(result,"zext i64 "+low+" to i128"); // 高位补零，把 low 从 i64 转为 i128
                        String prod=ir.emit(result,"mul i128 "+fraction+", "+magnitude); // 让 fraction 乘以 magnitude
                        String high=ir.emit(result,"lshr i128 "+prod+", 64"); // 把 prod 右移 64 位，高位补零
                        result.add(division.group(1)+" = trunc i128 "+high+" to i32"); // 只保留低位，把 high 从 i128 转为 i32
                        continue; // 跳过本轮剩下的代码，继续下一轮
                    } // 这个分支到这里结束
                } // 这个分支到这里结束
                if (mixed && remainder && (magnitude & (magnitude-1))!=0 && range.lo()<0 // 检查数据的最大绝对值
                        && block.lines.stream().noneMatch(s->s.endsWith(" = sdiv i32 "+x+", "+division.group(4)))) { // 没有对应的除法可共享商，才单独处理这条取余
                    if (narrowRemainder(result,division.group(1),x,magnitude,range,expressions,known)) continue; // 如果 narrowRemainder 的检查通过，就跳过这一项
                    long reciprocal=Long.divideUnsigned(-1L,magnitude)+1; // 为乘法求余准备按 2 的 64 次方放大的倒数
                    LinearInput f=linearInput(x,expressions,known); // 从表达式中提取来源、倍率和偏移
                    if (f.scale<=1 || f.bias<0 || f.bias>=f.scale) f=new LinearInput(x,1,0); // 倍数和偏移不合适时，退回使用完整的被除数
                    String wide=ir.emit(result,"sext i32 "+f.source+" to i64"); // 保留符号扩宽整数，给中间计算留出空间
                    String low=ir.emit(result,"mul i64 "+wide+", "+(reciprocal*f.scale)); // 把两项相乘，结果记作 low
                    if (f.bias!=0) low=ir.emit(result,"add i64 "+low+", "+(reciprocal*f.bias)); // 若 f.bias 不为零，就把两项加起来，结果记作 low
                    String fraction=ir.emit(result,"zext i64 "+low+" to i128"); // 高位补零，把 low 从 i64 转为 i128
                    String prod=ir.emit(result,"mul i128 "+fraction+", "+magnitude); // 让 fraction 乘以 magnitude
                    String high=ir.emit(result,"lshr i128 "+prod+", 64"); // 把 prod 右移 64 位，高位补零
                    String rem=ir.emit(result,"trunc i128 "+high+" to i32"); // 只保留低位，把 high 从 i128 转为 i32
                    String sign=ir.emit(result,"ashr i32 "+f.source+", 31"); // 将符号位铺满，负数得到全 1，其他数得到 0
                    String bias=ir.emit(result,"and i32 "+sign+", "+(1-magnitude)); // 按位与留下两边共同为 1 的位，结果记作 bias
                    result.add(division.group(1)+" = add i32 "+rem+", "+bias); // 计算 rem 加 bias
                    continue; // 跳过本轮剩下的代码，继续下一轮
                } // 这个分支到这里结束
                if (range.lo()<0 && magnitude>1 && (magnitude & (magnitude-1))==0 && remainder) { // 检查数据的最大绝对值
                    String negative=ir.emit(result,"icmp slt i32 "+x+", 0"); // 判断 x 是否小于 0
                    String inverse=ir.emit(result,"sub i32 0, "+x); // 取 x 的相反数
                    String positive=ir.emit(result,"and i32 "+x+", "+(magnitude-1)); // 按位与留下两边共同为 1 的位，结果记作 positive
                    String masked=ir.emit(result,"and i32 "+inverse+", "+(magnitude-1)); // 按位与留下两边共同为 1 的位，结果记作 masked
                    String minus=ir.emit(result,"sub i32 0, "+masked); // 取 masked 的相反数
                    result.add(division.group(1)+" = select i1 "+negative+", i32 "+minus+", i32 "+positive); // 用 select 根据条件选出要保留的值
                    continue; // 跳过本轮剩下的代码，继续下一轮
                } // 这个分支到这里结束
                if (divisor==2 && !remainder && range.lo()<0 && // 检查取值范围和符号限制
                        selectHalf(result,division.group(1),x,expressions)) continue; // 跳过本轮剩下的代码，继续下一轮
                String quotient; // 准备保存商，最后根据原指令决定返回商还是余数
                if (magnitude == 1) quotient = x; // 若 magnitude 等于 1，就把 x 作为商
                else if (range.lo()>=0 && (magnitude & (magnitude-1))==0) // 检查数据的最大绝对值
                    quotient=ir.emit(result,"lshr i32 "+x+", "+Long.numberOfTrailingZeros(magnitude)); // 逻辑右移，高位补零，结果记作 quotient
                else if ((magnitude & (magnitude - 1)) == 0) { // 检查数据的最大绝对值
                    int shift = Long.numberOfTrailingZeros(magnitude); // 数最低位起连续的 0，确定要移多少位
                    String sign = shift==1 ? null : ir.emit(result, "ashr i32 " + x + ", 31"); // 将符号位铺满，负数得到全 1，其他数得到 0，条件不符就留空
                    String bias = shift==1 ? ir.emit(result, "lshr i32 "+x+", 31") // 根据条件决定是否把 x 右移 31 位，高位补零
                            : ir.emit(result, "and i32 " + sign + ", " + (magnitude - 1)); // 按位与留下两边共同为 1 的位
                    String adjusted = ir.emit(result, "add i32 " + x + ", " + bias); // 让 x 加上 bias
                    quotient = ir.emit(result, "ashr i32 " + adjusted + ", " + shift); // 把 adjusted 右移 shift 位，保留符号
                } else { // 除数的绝对值不是 2 的幂，就用乘近似倒数再移位的办法
                    int shift = 63-Long.numberOfLeadingZeros(magnitude); // 根据前面的值计算移位量
                    long scale=1L<<shift, multiplier=(scale+magnitude-1)/magnitude; // 按选定的移位数放大倒数，向上取整得到乘数
                    while (range.magnitude()*(multiplier*magnitude-scale)>=scale) { // 误差还太大就多保留一位精度，再算一次乘数
                        shift++; // 把移位量加一
                        scale<<=1; // 左移，扩大 scale
                        multiplier=(scale+magnitude-1)/magnitude; // 重新把放大后的倒数向上取整，得到当前精度下的乘数
                    } // 重新检查循环条件，决定是否继续
                    String wide = ir.emit(result, (range.lo()>=0?"zext":"sext")+" i32 " + x + " to i64"); // 高位补零，把 x 转成 i64
                    String product = ir.emit(result, "mul i64 " + wide + ", " + multiplier); // 让 wide 乘以 multiplier
                    String shifted = ir.emit(result, "ashr i64 " + product + ", " + shift); // 把 product 右移 shift 位，保留符号
                    String narrow = ir.emit(result, "trunc i64 " + shifted + " to i32"); // 只保留低位，把 shifted 从 i64 转为 i32
                    if (range.lo()>=0) quotient=narrow; // 若 range 的下界至少为 0，就把 narrow 作为商
                    else { // 被除数可能为负，右移后还需修正到向零截断的结果
                        String sign = ir.emit(result, "lshr i32 " + x + ", 31"); // 把 x 右移 31 位，高位补零
                        quotient = ir.emit(result, "add i32 " + narrow + ", " + sign); // 让 narrow 加上 sign
                    } // 这个分支到这里结束
                } // 这个分支到这里结束
                if (divisor < 0) quotient = ir.emit(result, "sub i32 0, " + quotient); // 若 divisor 小于 0，就取 quotient 的相反数
                if (division.group(2).equals("sdiv")) result.add(division.group(1) + " = add i32 " + quotient + ", 0"); // 若操作是 sdiv，就加零让值保持不变，同时保留原来的结果名
                else { // 原指令要求余数，用被除数减去商乘除数
                    String product = ir.emit(result, "mul i32 " + quotient + ", " + divisor); // 让 quotient 乘以 divisor
                    result.add(division.group(1) + " = sub i32 " + x + ", " + product); // 计算 x 减 product
                } // 这个分支到这里结束
            } // 对 line 的处理结束，继续看下一项
            block.lines = result; // 把整理后的指令写回 block 块
        } // 对 block 的处理结束，继续看下一项
    } // lowerConstantDivision 处理完毕

} // Arithmetic 的定义到这里结束

final class QuotientRuns { // 按批次处理连续除法以及相关的商或余数和
    private final Optimizer ir; // 保存共享的优化器，生成临时名和调用其他优化时用它
    QuotientRuns(Optimizer ir) { this.ir=ir; } // 保存当前优化器引用

    void run(Map<String,BasicBlock> blocks,BasicBlock head) { // 识别重复相除的循环，组合一批商及累计项
        if (head.predecessors.size()!=2 || head.lines.size()!=4) return; // 循环头必须有两个前驱且正好四条指令，才符合这里的模式
        Matcher branch=COND.matcher(terminator(head)); // 尝试提取分支条件以及真、假两个去向
        if (!branch.matches() || !head.lines.get(2).startsWith(branch.group(1)+" = ")) return; // 检查条件跳转的格式和操作数，有一项不合要求就提前返回
        Matcher test=COMPARE.matcher(head.lines.get(2).split(" = ",2)[1]); // 尝试提取比较方式和左右两个操作数
        if (!test.matches() || !Set.of("ne","sgt","slt").contains(test.group(1)) || !test.group(3).equals("0")) return; // 只处理与零比较的非零、大于零或小于零三种判断
        String x=test.group(2); // 从匹配结果中取出左操作数
        BasicBlock body=blocks.get(branch.group(2)); // 找到条件成立时会进入的块
        if (body==head || body.predecessors.size()!=1 || !head.predecessors.contains(body) // 检查块的前驱和跳转关系
                || !terminator(body).equals("br label %"+head.name) // 循环体执行完必须直接跳回循环头
                || body.lines.size()<3 || body.lines.size()>4 || branch.group(2).equals(branch.group(3))) return; // 提前结束当前方法
        Map<String,String> next=new LinkedHashMap<>(), ops=new HashMap<>(); // 分别记录下一轮使用的值、涉及的运算
        for (int i=0;i<2;i++) { // 从 0 开始，用 i 依次处理 2 项
            String phi=head.lines.get(i); // 取出循环头的指令中下标为 i 的那一行
            if (!phi.contains(" = phi i32 ")) return; // 如果 phi 中没有 “= phi i32”，就提前返回
            next.put(phi.split(" = ")[0],edgeValue(phi,body.name)); // 把这次算出的值记到 next，后面用同一名字就能取到
        } // 本轮处理完，更新 i 再检查循环条件
        if (!next.containsKey(x) || next.containsValue(null)) return; // 如果 next 中没有 x 或 containsValue 返回真，就提前返回
        String sum=next.keySet().stream().filter(s->!s.equals(x)).findFirst().orElseThrow(); // 除了每轮变小的 x，另一个回传变量就是待检查的累加量
        for (String line:body.lines.subList(0,body.lines.size()-1)) { // 逐行检查计算部分，最后一条跳转单独处理
            String[] parts=line.split(" = ",2); // 把参数列表拆成单个参数
            if (parts.length!=2 || !BINARY.matcher(parts[1]).matches()) return; // 如果 parts.length 不等于 2 或没有匹配到整数二元运算，就提前返回
            ops.put(parts[0],parts[1]); // 记下涉及的运算，按 parts[0] 查找
        } // 对 line 的处理结束，继续看下一项
        Matcher div=BINARY.matcher(ops.getOrDefault(next.get(x),"")); // 按整数二元运算的格式匹配，提取运算符和左右两项
        Matcher add=BINARY.matcher(ops.getOrDefault(next.get(sum),"")); // 按整数二元运算的格式匹配，提取运算符和左右两项
        if (!div.matches() || !div.group(1).equals("sdiv") || !div.group(2).equals(x) // 检查整数二元运算的格式和操作数
                || !add.matches() || !Set.of("add","sub").contains(add.group(1))) return; // 提前结束当前方法
        Integer d=constant(div.group(3)); // 检查右操作数能否直接读成整数常量
        if (d==null || d<=1 || d>46340) return; // 如果 d 还没确定或 d 不超过 1 或 d 大于 46340，就提前返回
        boolean left=add.group(2).equals(sum); // 记下左操作数和 sum 是否相同
        if (!left && (!add.group(1).equals("add") || !add.group(3).equals(sum))) return; // 如果左侧不符合条件且操作不是 add 或右操作数与 sum 不同，就提前返回
        String term=add.group(left?3:2); // 从匹配结果中取出 add 匹配的内容
        boolean residue=ops.getOrDefault(term,"").equals("srem i32 "+x+", "+d); // 看每次累加的是否是 x 除以 d 的余数
        if (!residue && !term.equals(x) && !term.equals(next.get(x))) return; // 这里只处理累加余数、当前值或下一次商的情况
        if (ops.size()!=(residue?3:2)) return; // 如果涉及的运算的数量不等于 residue?3:2，就提前返回

        int power=d, width=1; // 先按只合并一轮计算，之后逐步扩大 d 的幂
        while (width<6 && power<=Integer.MAX_VALUE/d) {power*=d;width++;} // 只要 width 小于 6 且 power 不超过整数上限/d 就继续下一步
        List<String> code=new ArrayList<>(); // 准备存放将要生成的指令
        List<String> partial=new ArrayList<>(); // 准备存放各组的部分结果
        for (int j=1,m=d;j<width;j++,m*=d) // 逐个准备 d、d 的平方等除数，直接从 x 求出各轮的商
            partial.add(ir.emit(code,"sdiv i32 "+x+", "+m)); // 求 x 除以 m 的整数商
        String end=next.get(x); // 查找下一轮使用的值，用 x 定位
        code.add(end+" = sdiv i32 "+x+", "+power); // 做有符号除法，商向零截断
        while (partial.size()>1) { // 只要各组的部分结果的数量大于 1 就继续下一步
            List<String> merged=new ArrayList<>(); // 准备存放合并后的指令
            for (int j=0;j<partial.size();j+=2) { // 用 j 逐项遍历各组的部分结果，每次前进 2 项
                String v=partial.get(j); // 用 j 在各组的部分结果里查找对应项
                if (j+1<partial.size()) v=ir.emit(code,"add i32 "+v+", "+partial.get(j+1)); // 若 j+1 小于各组的部分结果的数量，就把两项加起来，结果记作 v
                merged.add(v); // 把 v 加入 merged
            } // 本轮处理完，更新 j 再检查循环条件
            partial=merged; // 把 merged 作为当前的 partial
        } // 重新检查循环条件，决定是否继续
        String middle=partial.get(0), delta; // 中间各轮的商已经加在一起，接下来求整组对累积量的贡献
        if (residue) { // 这里处理标记 residue 为真的情况
            String a=ir.emit(code,"mul i32 "+middle+", "+(d-1)); // 把两项相乘，结果记作 a
            String b=ir.emit(code,"mul i32 "+end+", "+d); // 让 end 乘以 d
            String t=ir.emit(code,"sub i32 "+x+", "+a); // 用 x 减去 a
            delta=ir.emit(code,"sub i32 "+t+", "+b); // 用 t 减去 b
        } else delta=ir.emit(code,"add i32 "+middle+", "+term); // 让 middle 加上 term
        code.add(next.get(sum)+" = "+add.group(1)+" i32 "+sum+", "+delta); // 把结果名和改写后的表达式拼成一条指令
        code.add(terminator(body)); // 把循环体的末行加入 code
        body.lines=code; // 把整理后的指令写回 body 块
    } // run 处理完毕
} // QuotientRuns 的定义到这里结束
