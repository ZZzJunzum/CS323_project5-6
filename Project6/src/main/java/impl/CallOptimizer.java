package impl; // 和其他优化类放在同一个包，方便共享类和方法

import java.util.*; // 引入存指令、查名字和去重用的集合
import java.util.regex.*; // 用正则从 IR 文本中提取操作数和标签
import static impl.IR.*; // 直接使用 IR 里的类型、指令匹配规则和图操作


final class CallOptimizer { // 先把变量整理成适合 SSA 的形式，两轮之间再展开合适的函数调用
    private final Optimizer ir; // 保存共享的优化器，生成临时名和调用其他优化时用它
    CallOptimizer(Optimizer ir) { this.ir = ir; } // 保存同一个优化器，拆字段和内联时都从这里取新编号

    private static final Pattern GLOBAL_INT = Pattern.compile("(?:.* = load i32|store i32 [^,]+), ptr (@global\\.[A-Za-z0-9_]+)"); // 定义正则，后面用来识别全局整数
    private static final Pattern POWER = Pattern.compile("(%\\w+) = call i32 @__spl_pow\\(i32 ([^,]+), i32 ([^,)]+)\\)"); // 定义正则，后面用来识别幂函数调用
    private static final Pattern FIXED_FIELD = Pattern.compile("(%v\\d+) = getelementptr .+, ptr (%v\\d+), i32 0, i32 (\\d+)"); // 定义正则，后面用来识别固定字段的地址
    private static final Pattern AGGREGATE = Pattern.compile("(%v\\d+) = alloca (?:\\[.+\\]|%struct\\.\\w+)"); // 定义正则，后面用来识别聚合对象的分配

    List<String> splitRecordArrays(List<String> body) { // 例如把点数组拆成 x 数组和 y 数组，访问第 i 个点时下标仍是 i
        record Stream(String shape,Map<String,String> fields) {} // 记录数组形状与各字段拆分后的存储
        record Item(String base,String index) {} // 保存一个数组元素的基址和下标
        Map<String,Stream> streams=new LinkedHashMap<>(); // 用原数组名查拆分方案，里面会记每个字段的新数组名
        for (String line:body) { // 逐行扫描函数体
            Matcher alloc=RECORD_ARRAY.matcher(line); // 尝试匹配结构体数组分配
            if (!alloc.matches()) continue; // 如果没有匹配到结构体数组分配，就跳过这一项
            Type record=ir.structs.get(alloc.group(3)); // 用结构体名去 IRGenerator 留下的 structs 表里查字段
            if (record==null || record.fields().size()>32 || record.fields().stream().anyMatch(f->f.type()!=INT)) continue; // 只处理类型已知、字段不超过 32 个且全都是整数的结构体
            streams.put(alloc.group(1),new Stream("["+alloc.group(2)+" x i32]",new LinkedHashMap<>())); // 新数组长度与原数组相同，元素换成 i32，字段名表先留空
        } // 对 line 的处理结束，继续看下一项
        if (streams.isEmpty()) return body; // 一个能拆的数组都没有，就直接返回原函数体
        Map<String,Item> items=new LinkedHashMap<>(); // 从元素地址反查它属于哪个数组、使用哪个下标
        Map<String,String> baseOfField=new LinkedHashMap<>(), ordinal=new LinkedHashMap<>(); // 从字段地址分别查出所属数组和字段编号
        Map<String,Set<String>> reads=new LinkedHashMap<>(); // 记录同一个基本块里对同一数组读过哪些不同字段
        for (String line:body) { // 第二遍看数组怎么被使用，遇到不能拆的用法就取消这项计划
            if (line.endsWith(":")) reads.clear(); // 标签表示进入了新的基本块，重新统计这里读取的字段
            Matcher item=RECORD_ITEM.matcher(line), field=RECORD_FIELD.matcher(line); // 分别匹配结构体数组元素的地址和结构体字段的地址
            if (item.matches() && streams.containsKey(item.group(2))) { // 找到候选数组里某个元素的地址，例如 points[i]
                items.put(item.group(1),new Item(item.group(2),item.group(3))); // 记下元素指针对应的数组名和下标 i
            } else if (field.matches() && items.containsKey(field.group(2))) { // 如果又通过这个指针取字段，就能追到 points[i].x
                String base=items.get(field.group(2)).base(); // 从字段地址追到它所属的结构体数组
                Stream s=streams.get(base); // 取出这个数组的拆分计划，之前也可能已经被排除
                baseOfField.put(field.group(1),base); // 记下字段所属的对象，按结果名查找
                ordinal.put(field.group(1),field.group(3)); // 在 ordinal 中记录结果名对应字段编号
                if (s!=null) s.fields().computeIfAbsent(field.group(3),k->ir.temporary()); // 这个字段第一次出现才分配新数组名，之后访问同一字段就复用
            } else { // 不是可以直接拆开的字段访问，还要检查有没有整块使用数组
                Matcher read=LOAD.matcher(line); // 尝试匹配读取指令
                if (read.matches() && baseOfField.containsKey(read.group(2))) { // 读的是已经登记的字段地址，接着统计这个块里读了哪些字段
                    String base=baseOfField.get(read.group(2)); // 查找字段所属的对象，用源地址定位
                    Set<String> used=reads.computeIfAbsent(base,k->new HashSet<>()); // 取这个数组在本块已读的字段集合，第一次遇到就建空集合
                    used.add(ordinal.get(read.group(2))); // 把读到的字段编号放进去，同一字段读多次也只算一个
                    if (used.size()>3) streams.remove(base); // 同一块读取超过三个不同字段时，这份实现选择保留原布局
                } // 这个分支到这里结束
                int eq=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
                Matcher operands=REGISTER.matcher(eq<0?line:line.substring(eq+3)); // 准备找出这段文字里所有以 % 开头的名字
                while (operands.find()) { // 在这条指令里继续查找寄存器名
                    String use=operands.group(); // 从匹配结果中取出当前寄存器名
                    streams.remove(use); // 整个数组地址还被其他指令直接使用，就不能只留下字段数组
                    Item escaped=items.get(use); // 看这个名字是不是先前算出的某个结构体元素的地址
                    if (escaped!=null) streams.remove(escaped.base()); // 如果一个完整元素的地址被拿去别处用，所属数组也不能拆
                } // 重新检查循环条件，决定是否继续
            } // 这个分支到这里结束
        } // 对 line 的处理结束，继续看下一项
        if (streams.isEmpty()) return body; // 经使用情况筛选后没有剩余候选，就无需重写函数体
        List<String> result=new ArrayList<>(); // 按原顺序收集结果，稍后统一返回或写回
        for (String line:body) { // 第三遍按已经确定的拆分计划真正改写指令
            Matcher alloc=RECORD_ARRAY.matcher(line), item=RECORD_ITEM.matcher(line), field=RECORD_FIELD.matcher(line); // 区分分配数组、定位元素、定位字段这三步
            if (alloc.matches() && streams.containsKey(alloc.group(1))) { // 这里只替换通过全部检查的结构体数组分配
                Stream s=streams.get(alloc.group(1)); // 按原数组名取出每个字段对应的新数组
                for (String pointer:s.fields().values()) result.add(pointer+" = alloca "+s.shape()); // 每个用到的字段单独生成一条 alloca，长度和原数组一致
                continue; // 新数组已经分配好，跳过原先分配整个结构体数组的指令
            } // 这个分支到这里结束
            if (item.matches() && streams.containsKey(item.group(2))) continue; // 拆开后按字段数组直接寻址，不再需要原来的中间元素指针
            if (field.matches() && items.containsKey(field.group(2))) { // 匹配到结构体字段的地址且 items 中有结构体地址时进入这个分支
                Item it=items.get(field.group(2)); // 通过原元素指针查出数组名和当时使用的下标
                Stream s=streams.get(it.base()); // 确认这个元素所属的数组最后仍然允许拆分
                if (s!=null) line=field.group(1)+" = getelementptr "+s.shape()+", ptr "+s.fields().get(field.group(3)) // 保留原字段指针的结果名，改成直接在对应的字段数组里算地址
                        +", i32 0, i32 "+it.index(); // 仍用原来的元素下标，只把基址换成单独的字段数组
            } // 这个分支到这里结束
            result.add(line); // 把处理后的这一行放进结果，没参与拆分的行保持原样
        } // 对 line 的处理结束，继续看下一项
        return result; // 把 splitRecordArrays 得到的结果交回调用者
    } // splitRecordArrays 处理完毕

    List<String> splitAggregates(List<String> body) { // 将可独立寻址的聚合对象拆成较小存储
        Map<String,Map<String,String>> slots=new LinkedHashMap<>(); // 建表记录局部存储位置
        Map<String,String> parent=new LinkedHashMap<>(), substitute=new LinkedHashMap<>(); // 分别记录上一级的对应关系、substitute
        for (String line:body) { // 逐行扫描函数体
            Matcher alloca=AGGREGATE.matcher(line); // 尝试匹配聚合对象的分配
            if (alloca.matches()) slots.put(alloca.group(1),new LinkedHashMap<>()); // 若匹配到聚合对象的分配，就记下局部存储位置
        } // 对 line 的处理结束，继续看下一项
        if (slots.isEmpty()) return body; // 如果局部存储位置为空，就保留原函数体
        for (String line:body) { // 逐行扫描函数体
            Matcher gep=FIXED_FIELD.matcher(line); // 尝试匹配固定字段的地址
            if (gep.matches() && slots.containsKey(gep.group(2))) { // 匹配到固定字段的地址且 slots 中有对象地址时进入这个分支
                String base=gep.group(2), field=gep.group(1); // 分清哪个是原结构体地址，哪个是新算出的字段地址
                if (slots.get(base).size()>=64) { slots.remove(base); continue; } // slots.get(base) 的数量至少为 64 时，从 slots 去掉 base，跳到下一轮
                parent.put(field,base); // 记下上一级的对应关系，按 field 查找
                substitute.put(field,slots.get(base).computeIfAbsent(gep.group(3),k->ir.temporary())); // 把对应关系存进 substitute，稍后按键查找
                continue; // 跳过本轮剩下的代码，继续下一轮
            } // 这个分支到这里结束
            int pos=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            Matcher use=REGISTER.matcher(pos<0 ? line : line.substring(pos+3)); // 准备找出这段文字里所有以 % 开头的名字
            while (use.find()) { // 在这条指令里继续查找寄存器名
                String value=use.group(); // 从匹配结果中取出当前寄存器名
                slots.remove(value); // 从 slots 去掉 value
                if (!parent.containsKey(value)) continue; // 如果 parent 中没有 value，就跳过这一项
                if (!LOAD.matcher(line).matches() && !STORE.matcher(line).matches()) slots.remove(parent.get(value)); // 若没有匹配到读取指令且没有匹配到写入指令，就从 slots 去掉 parent[value]
            } // 重新检查循环条件，决定是否继续
        } // 对 line 的处理结束，继续看下一项
        if (slots.isEmpty()) return body; // 如果局部存储位置为空，就保留原函数体
        List<String> result=new ArrayList<>(); // 按原顺序收集结果，稍后统一返回或写回
        for (String line:body) { // 逐行扫描函数体
            Matcher alloc=AGGREGATE.matcher(line), gep=FIXED_FIELD.matcher(line); // 分别匹配聚合对象的分配和固定字段的地址
            if (alloc.matches() && slots.containsKey(alloc.group(1))) { // 这里处理匹配到聚合对象的分配且 slots 中有 alloc 匹配出的第 1 项的情况
                for (String slot:slots.get(alloc.group(1)).values()) result.add(slot+" = alloca i32"); // 逐个取出 slots.get(alloc.group(1)) 里保存的内容
            } else if (!gep.matches() || !slots.containsKey(gep.group(2))) { // 这里处理没有匹配到固定字段的地址或 slots 中没有对象地址的情况
                int at=line.lastIndexOf(", ptr "); // 查找“, ptr”最后出现的位置
                if (at>=0) { // 这里处理这行定义了新值的情况
                    String ptr=line.substring(at+6); // 从 line 截出指针
                    if (slots.containsKey(parent.get(ptr))) line=line.substring(0,at+6)+substitute.get(ptr); // 若 slots 中有 parent[ptr]，就把各部分拼成这条指令
                } // 这个分支到这里结束
                result.add(line); // 把这条指令原样加入新列表
            } // 这个分支到这里结束
        } // 对 line 的处理结束，继续看下一项
        return result; // 把 splitAggregates 得到的结果交回调用者
    } // splitAggregates 处理完毕

    List<String> loopifyTailCalls(String header, List<String> body) { // 例如 return f(n-1) 可以尝试变成回跳。return 1+f(n-1) 还要加一，不能直接跳
        Matcher signature=Pattern.compile("define i32 @(\\w+)\\(((?:i32|ptr) %arg\\d+(?:, (?:i32|ptr) %arg\\d+)*)\\) \\{").matcher(header); // 按指令格式识别函数名和形参
        if (!signature.matches()) return body; // 如果没有匹配到模式 signature，就保留原函数体
        String[] parameters=signature.group(2).split(", "); // 把参数列表拆成单个参数
        int arity=parameters.length; // 记下 parameters 的长度
        String callee="call i32 @"+signature.group(1)+"("; // 把各部分拼成 callee 所需的文本
        if (body.stream().noneMatch(s->s.contains(callee))) return body; // 检查是否包含需要检查的内容，满足条件时保留原函数体
        List<String> returns=body.stream().filter(s->s.startsWith("ret ")).distinct().limit(2).toList(); // 最多收集两种不同的返回指令，足够判断所有返回是否一致
        String fixed=returns.size()==1 && returns.get(0).matches("ret i32 -?\\d+")?returns.get(0):null; // 从 returns 中查 0 对应的值，条件不符就留空
        Set<String> continuations=new HashSet<>(); // 用集合记录后续执行位置
        if (fixed!=null) for (int i=0;i+1<body.size();i++) { // 这里处理 fixed 已经有值的情况
            String line=body.get(i); // 取出函数体中下标为 i 的那一行
            if (line.endsWith(":") && body.get(i+1).equals(fixed)) // 这里处理 line 以“:”结尾且 body[i+1] 与 fixed 相同的情况
                continuations.add("br label %"+line.substring(0,line.length()-1)); // 无条件跳到 line.substring 块
        } // 本轮处理完，更新 i 再检查循环条件
        String top="p6tail"+ir.nextOptimized++; // 用独立编号生成新名字，避免与原代码重名
        Map<String,String> names=new LinkedHashMap<>(); // 建表记录原名和新值的对应关系
        names.put("%entry","%"+top); // 记住原名字对应的新值，改写后续引用时直接查表
        for (int i=0;i<arity;i++) names.put("%arg"+i,ir.fresh()); // 循环变量 i 从 0 开始，i 小于 arity 时继续
        List<List<String>> edges=new ArrayList<>(); // 准备存放控制流中的边
        for (int i=0;i<arity;i++) edges.add(new ArrayList<>(List.of("[ %arg"+i+", %entry ]"))); // 循环变量 i 从 0 开始，i 小于 arity 时继续
        List<String> rewritten=new ArrayList<>(); // 准备存放改写后的指令
        String block=top; // 把 top 作为当前块
        int jumps=0; // 把 jumps 设为 0
        for (int pos=1;pos<body.size();pos++) { // 用 pos 逐项遍历函数体
            String line=body.get(pos); // 取出函数体中下标为 pos 的那一行
            if (line.contains(" = alloca ")) return body; // 如果 line 中有 “= alloca”，就保留原函数体
            if (line.endsWith(":")) block=line.substring(0,line.length()-1); // 若 line 以“:”结尾，就从 line 截出当前块
            int start=line.indexOf(" = "+callee); // 查找目标内容首次出现的位置
            if (start<0) { rewritten.add(renameValues(line,names)); continue; } // start 小于 0 时，复制这条指令，同时换成当前路径的新名字，跳到下一轮
            if (pos+1>=body.size()) return body; // 如果 call 后没有下一条指令，就无法核对是不是紧接着返回
            String after=body.get(pos+1); // 取出调用的下一行，检查还有没有别的计算要做
            if (!after.equals("ret i32 "+line.substring(0,start)) && !after.equals(fixed) // 检查是否包含需要检查的内容
                    && !continuations.contains(after)) return body; // 返回原来的函数体
            String[] args=line.substring(start+3+callee.length(),line.length()-1).split(", "); // 把参数列表拆成单个参数
            if (args.length!=arity) return body; // 如果 args.length 不等于 arity，就保留原函数体
            for (int i=0;i<arity;i++) // 循环变量 i 从 0 开始，i 小于 arity 时继续
                edges.get(i).add("[ "+renameValues(args[i].substring(4),names)+", %"+block+" ]"); // 复制这条指令，同时换成当前路径的新名字
            rewritten.add("br label %"+top); // 无条件跳到 top 块
            jumps++; // 把 jumps 加一
            pos++; // 把位置加一
        } // 本轮处理完，更新 pos 再检查循环条件
        if (jumps==0) return body; // 如果 jumps 为零，就保留原函数体
        List<String> out=new ArrayList<>(List.of("entry:","br label %"+top,top+":")); // 拷贝当前内容，准备单独处理 out
        for (int i=0;i<arity;i++) out.add(names.get("%arg"+i)+" = phi "+parameters[i].substring(0,3)+" "+String.join(", ",edges.get(i))); // 循环变量 i 从 0 开始，i 小于 arity 时继续
        out.addAll(rewritten); // 将改写后的指令一起加入 out
        return out; // 把 loopifyTailCalls 得到的结果交回调用者
    } // loopifyTailCalls 处理完毕

    List<String> localizeGlobals(List<String> body) { // 将可安全局部化的全局整数访问转入局部槽
        Map<String,String> slots = new LinkedHashMap<>(); // 建表记录局部存储位置
        Set<String> written = new LinkedHashSet<>(); // 用集合记录有写入的对象
        for (String line : body) { // 逐行扫描函数体
            if (line.contains(" = call ") && !line.contains(" @read(") && !line.contains(" @write(") // 检查是否存在影响结果的调用
                    && !line.contains(" @__spl_pow(")) return body; // 返回原来的函数体
            Matcher access = GLOBAL_INT.matcher(line); // 尝试匹配全局整数
            if (!access.matches()) continue; // 如果没有匹配到全局整数，就跳过这一项
            slots.computeIfAbsent(access.group(1), k -> ir.temporary()); // 还没登记过才添加，已有记录不覆盖
            if (line.startsWith("store ")) written.add(access.group(1)); // 这次是写入，记下哪个全局对象在函数里会被修改
        } // 对 line 的处理结束，继续看下一项
        if (slots.isEmpty()) return body; // 如果局部存储位置为空，就保留原函数体
        List<String> result = new ArrayList<>(); // 按原顺序收集结果，稍后统一返回或写回
        result.add(body.get(0)); // 把 body[0] 加入 result
        slots.forEach((global, slot) -> { // 依次处理 slots 中的每个条目
            result.add(slot + " = alloca i32"); // 为临时数据分配局部空间
            String initial = ir.emit(result, "load i32, ptr " + global); // 从 global 指向的位置读出保存的值
            result.add("store i32 " + initial + ", ptr " + slot); // 把这次更新的结果写回目标地址
        }); // 这个条目的处理结束
        for (String line : body.subList(1, body.size())) { // 沿给定顺序依次检查 line 对应的内容
            Matcher access = GLOBAL_INT.matcher(line); // 尝试匹配全局整数
            if (access.matches()) line = line.substring(0, access.start(1)) + slots.get(access.group(1)); // 若匹配到全局整数，就把各部分拼成这条指令
            if (line.startsWith("ret ")) for (String global : written) { // 这里处理这条指令是返回的情况
                String current = ir.temporary(); // 分配一个新的 %v 名字，避免和原有结果冲突
                result.add(current + " = load i32, ptr " + slots.get(global)); // 从算好的地址读出保存的值
                result.add("store i32 " + current + ", ptr " + global); // 把这次更新的结果写回目标地址
            } // 对 global 的处理结束，继续看下一项
            result.add(line); // 把这条指令原样加入新列表
        } // 对 line 的处理结束，继续看下一项
        return result; // 把 localizeGlobals 得到的结果交回调用者
    } // localizeGlobals 处理完毕

    String powerHelper() { // 生成保留给未展开幂调用的二进制幂函数
        List<String> code=new ArrayList<>(List.of( // 拷贝当前内容，准备单独处理 code
            "define internal i32 @p6.binary.pow(i32 %base, i32 %power) {", "entry:", // 写出快速幂辅助函数的两个参数，分别是底数和指数
            "  %positive = icmp sgt i32 %power, 0", // 检查指数是不是正数
            "  br i1 %positive, label %loop, label %small", "small:", // 正数进入循环，零和负数走直接返回的路径
            "  %zero = icmp eq i32 %power, 0", // 指数为零时结果是 1
            "  %initial = zext i1 %zero to i32", // 把判断结果转成整数，零次幂得 1，负指数得 0
            "  ret i32 %initial", "loop:", // 小指数路径直接返回，接下来开始写循环体
            "  %e = phi i32 [ %power, %entry ], [ %rest, %loop ]", // 为每条来边列出对应的值，运行时只取其中一个
            "  %f0 = phi i32 [ %base, %entry ], [ %f4, %loop ]", // 为每条来边列出对应的值，运行时只取其中一个
            "  %p0 = phi i32 [ 1, %entry ], [ %p4, %loop ]")); // 为每条来边列出对应的值，运行时只取其中一个
        for (int i=0;i<4;i++) { // 从 0 开始，用 i 依次处理 4 项
            code.add("  %bit"+i+" = and i32 %e, "+(1<<i)); // 按位与留下两边共同为 1 的位
            code.add("  %take"+i+" = icmp ne i32 %bit"+i+", 0"); // 检查两边是否不同
            code.add("  %term"+i+" = select i1 %take"+i+", i32 %f"+i+", i32 1"); // 用 select 根据条件选出要保留的值
            code.add("  %p"+(i+1)+" = mul i32 %p"+i+", %term"+i); // 把两项相乘
            code.add("  %f"+(i+1)+" = mul i32 %f"+i+", %f"+i); // 把两项相乘
        } // 本轮处理完，更新 i 再检查循环条件
        code.addAll(List.of("  %rest = lshr i32 %e, 4","  %done = icmp eq i32 %rest, 0", // 将选中的内容一起加入 code
                "  br i1 %done, label %exit, label %loop","exit:","  ret i32 %p4","}")); // 指数处理完就返回累计乘积，否则再处理下一组二进制位
        return String.join("\n",code)+"\n"; // 逐行拼好快速幂函数并补上末尾换行
    } // powerHelper 处理完毕

    private String variablePower(List<String> out,String x,String e,Span range) { // 按指数范围和底数性质处理可变指数
        Integer base=constant(x); // 检查 x 能否直接读成整数常量
        if (range.hi()<0) return "0"; // 如果 range 的上界小于 0，就返回 0
        if (base!=null && base==0) { // 这里处理 base 已经有值且 base 为零的情况
            String zero=ir.emit(out,"icmp eq i32 "+e+", 0"); // 判断 e 是否等于 0
            return ir.emit(out,"zext i1 "+zero+" to i32"); // 把判断结果转成整数，真为 1，假为 0，返回结果名
        } // 上面的情况会直接返回，其余情况继续往下判断
        if (base!=null && Integer.bitCount(Math.abs(base))==1) { // 检查所需信息是否齐全
            int shift=Integer.numberOfTrailingZeros(base); // 数最低位起连续的 0，确定要移多少位
            String result="1"; // 把结果设为 1
            if (shift>0) { // 这里处理 shift 大于 0 的情况
                String n=ir.emit(out,"mul i32 "+e+", "+shift); // 让 e 乘以 shift
                String amount=ir.emit(out,"and i32 "+n+", 31"); // 保留 n 和 31 中同时为 1 的位
                result=ir.emit(out,"shl i32 1, "+amount); // 把 1 左移 amount 位
            } // 这个分支到这里结束
            if (base<0) { // 这里处理 base 小于 0 的情况
                String bit=ir.emit(out,"and i32 "+e+", 1"); // 保留 e 和 1 中同时为 1 的位
                String odd=ir.emit(out,"icmp ne i32 "+bit+", 0"); // 判断 bit 是否不等于 0
                String negative=ir.emit(out,"sub i32 0, "+result); // 取 result 的相反数
                result=ir.emit(out,"select i1 "+odd+", i32 "+negative+", i32 "+result); // odd 为真时取 negative，否则取 result
            } // 这个分支到这里结束
            String check=ir.emit(out,shift==0?"icmp sge i32 "+e+", 0": // 判断 e 是否大于等于 0
                    "icmp ult i32 "+e+", "+(1+31/shift)); // 检查移位总量是否仍在 32 位允许的范围内
            return ir.emit(out,"select i1 "+check+", i32 "+result+", i32 0"); // 用 select 根据条件选出要保留的值，返回结果名
        } // 上面的情况会直接返回，其余情况继续往下判断
        if (range.hi()>255) return null; // 如果 range 的上界大于 255，就返回 null
        String result="1", factor=x; // 累积乘积从 1 开始，第一份乘数是原来的底数
        for (int mask=1;mask<=range.hi();mask*=2) { // 每轮跨度加倍，把相邻两组合成更大的一组
            String bit=ir.emit(out,"and i32 "+e+", "+mask); // 保留 e 和 mask 中同时为 1 的位
            String used=ir.emit(out,"icmp ne i32 "+bit+", 0"); // 判断 bit 是否不等于 0
            String term=ir.emit(out,"select i1 "+used+", i32 "+factor+", i32 1"); // 用 select 根据条件取值，结果记作 term
            result=result.equals("1")?term:ir.emit(out,"mul i32 "+result+", "+term); // 根据条件决定是否让 result 乘以 term
            if (2*mask<=range.hi()) factor=ir.emit(out,"mul i32 "+factor+", "+factor); // 若 2*mask 不超过 range 的上界，就让 factor 乘以 factor
        } // 本轮处理完，更新 mask 再检查循环条件
        if (range.lo()>=0) return result; // 如果 range 的下界至少为 0，就返回 result
        String valid=ir.emit(out,"icmp sge i32 "+e+", 0"); // 判断 e 是否大于等于 0
        return ir.emit(out,"select i1 "+valid+", i32 "+result+", i32 0"); // 用 select 根据条件选出要保留的值，返回结果名
    } // variablePower 处理完毕

    void expandPowers(Collection<BasicBlock> blocks) { // 识别幂函数调用并展开适合的计算
        for (BasicBlock b : blocks) { // 逐块查找调用幂函数的指令
            if (b.lines.stream().noneMatch(s->s.contains(" = call i32 @__spl_pow("))) continue; // 检查是否存在影响结果的调用，满足条件时跳到下一轮
            Map<String,Span> known=new LinkedHashMap<>(); // 建表记录已经确定的范围
            List<String> out = new ArrayList<>(); // 准备存放新生成的指令
            for (String line : b.lines) { // 逐行检查 b 的指令
                Matcher m = POWER.matcher(line); // 尝试匹配幂函数调用
                if (!m.matches()) { // 这里处理没有匹配到幂函数调用的情况
                    int eq=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
                    if (eq>=0) known.put(line.substring(0,eq),Span.infer(known,line.substring(eq+3))); // 若这行定义了新值，就记下该结果的取值范围，供后续判断使用
                    out.add(line); // 把这条指令原样加入新列表
                    continue; // 跳过本轮剩下的代码，继续下一轮
                } // 这个分支到这里结束
                Integer power=constant(m.group(3)); // 检查 m 匹配出的第 3 项能否直接读成整数常量
                if (power==null) { // 这里处理 power 还没确定的情况
                    String value=variablePower(out,m.group(2),m.group(3),Span.get(known,m.group(3))); // 按指数范围和底数性质处理可变指数
                    out.add(value==null?line:m.group(1)+" = add i32 "+value+", 0"); // 加零让值保持不变，同时保留原来的结果名
                    continue; // 跳过本轮剩下的代码，继续下一轮
                } // 这个分支到这里结束
                if (power > 1024 && constant(m.group(2)) == null) { // 这里处理 power 大于 1024 且解析出的整数还没确定的情况
                    out.add(line); // 把这条指令原样加入新列表
                    continue; // 跳过本轮剩下的代码，继续下一轮
                } // 这个分支到这里结束
                String factor = m.group(2), product = power < 0 ? "0" : "1"; // 取出底数，负指数按项目约定返回 0，其他情况从 1 开始累乘
                for (int n = power; n > 0; n >>>= 1) { // 逐位查看二进制，处理完最低位就把数右移
                    if ((n & 1) != 0) product = product.equals("1") ? factor // n & 1 不为零时，根据条件决定是否让 product 乘以 factor
                            : ir.emit(out, "mul i32 " + product + ", " + factor); // 让 product 乘以 factor
                    if (n > 1) factor = ir.emit(out, "mul i32 " + factor + ", " + factor); // 若 n 大于 1，就让 factor 乘以 factor
                } // 本轮处理完，更新 n 再检查循环条件
                out.add(m.group(1) + " = add i32 " + product + ", 0"); // 加零让值保持不变，同时保留原来的结果名
            } // 对 line 的处理结束，继续看下一项
            b.lines = out; // 把整理后的指令写回 b 块
        } // 对 b 的处理结束，继续看下一项
    } // expandPowers 处理完毕

    private static final Pattern QUICK_SIG=Pattern.compile("define i32 @(\\w+)\\(((?:(?:i32|ptr) %arg\\d+, )*(?:i32|ptr) %arg\\d+)\\) \\{"); // 定义正则，后面用来识别函数签名
    private static final Pattern QUICK_CALL=Pattern.compile("(%\\w+) = call i32 @(\\w+)\\((.+)\\)"); // 定义正则，后面用来识别调用点
    private record InnerLoop(int arity,int slot,String state,String next,List<String> code,String test, // 保存短循环的形参、状态、测试及返回方案
                             boolean again,String answer,boolean writes) {} // 再记下什么时候回跳、返回哪个值、有没有写内存
    private final Map<String,InnerLoop> shortCalls=new LinkedHashMap<>(); // 建表记录可以在调用处展开的短循环

    void registerShortLoop(String header,String text) { // 保存可在调用点插入的小循环函数
        Matcher sig=QUICK_SIG.matcher(header); // 尝试匹配函数签名
        if (!sig.matches() || text.length()>1800) return; // 如果没有匹配到函数签名或 text 的长度大于 1800，就提前返回
        List<String> body=text.lines().map(String::trim).toList(); // 收集 text.lines().map(String::trim)，供后面遍历
        int n=body.size(); // 统计循环体的数量
        if (n<8 || n>24 || !body.get(0).equals("entry:") || !body.get(2).endsWith(":") // 只登记符合固定块布局和长度限制的短循环
                || !body.get(n-2).endsWith(":") || !body.get(n-1).startsWith("ret i32 ")) return; // 提前结束当前方法
        String h=body.get(2).replace(":",""),leave=body.get(n-2).replace(":",""); // 分别提取循环头和出口的标签名
        if (!body.get(1).equals("br label %"+h)) return; // 函数入口必须直接跳到这个循环头
        Matcher branch=COND.matcher(body.get(n-3)); // 尝试提取分支条件以及真、假两个去向
        if (!branch.matches() || !Set.of(h,leave).equals(new HashSet<>(List.of(branch.group(2),branch.group(3))))) return; // 检查条件跳转的格式和操作数，有一项不合要求就提前返回
        if (body.subList(4,n-3).stream().noneMatch(line->line.startsWith(branch.group(1)+" = "))) return; // 检查匹配到的操作数是否符合要求，满足条件时提前返回
        String phi=body.get(3); // 取出循环体中下标为 3 的那一行
        if (!phi.contains(" = phi i32 ")) return; // 如果 phi 中没有 “= phi i32”，就提前返回
        String seed=edgeValue(phi,"entry"),update=edgeValue(phi,h); // 取出入口带来的初值和每次回跳带来的新值
        if (seed==null || !seed.matches("%arg\\d+") || update==null || update.equals("undef")) return; // 检查所需信息是否齐全，有一项不合要求就提前返回
        int id=Integer.parseInt(seed.substring(4)),arity=sig.group(2).split(", ").length; // 确定初值来自第几个形参，同时统计参数个数
        boolean writes=false; // 把 writes 标为假
        for (int i=4;i<n-3;i++) { // 循环变量 i 从 4 开始，i 小于 n-3 时继续
            String line=body.get(i); // 取出循环体中下标为 i 的那一行
            if (line.contains(" = phi ") || line.contains("alloca ") || line.contains("call ") // 检查是否涉及额外的内存分配
                    || line.contains("undef") || line.contains("poison") // 含未定义值或 poison 的循环不直接搬到调用点
                    || (!line.contains(" = ") && !line.startsWith("store "))) return; // 提前结束当前方法
            writes|=line.startsWith("store "); // 把这项标记合并到 writes
        } // 本轮处理完，更新 i 再检查循环条件
        for (String line:body.subList(4,n)) { // 从 body.subList(4,n) 中逐个取出 line
            Matcher regs=REGISTER.matcher(line); // 准备找出这段文字里所有以 % 开头的名字
            while (regs.find()) if (regs.group().equals(seed)) return; // 在这条指令里继续查找寄存器名
        } // 对 line 的处理结束，继续看下一项
        String answer=body.get(n-1).substring(8); // 跳过 ret i32 前缀，取得返回值
        if (answer.equals("undef") || answer.equals("poison")) return; // 出现“answer 与 “undef” 相同”等情况之一就提前返回
        shortCalls.put(sig.group(1),new InnerLoop(arity,id,phi.substring(0,phi.indexOf(" = ")),update, // 用函数名登记短循环及其参数信息，留给调用点展开
                body.subList(4,n-3),branch.group(1),branch.group(2).equals(h),answer,writes)); // 保存循环体、回跳方向和返回值，方便在调用点展开
    } // registerShortLoop 处理完毕

    void insertShortLoops(Map<String,BasicBlock> blocks) { // 在预算允许的调用点插入已登记的循环
        if (shortCalls.isEmpty()) return; // 如果可以在调用处展开的短循环为空，就提前返回
        Map<String,BasicBlock> order=new LinkedHashMap<>(); // 建表记录调整后的顺序
        List<BasicBlock> deferred=new ArrayList<>(); // 准备存放暂缓处理的指令
        int budget=180; // 把剩余预算设为 180
        for (BasicBlock start:blocks.values()) { // 逐块检查能否把已登记的短循环放进调用者
            BasicBlock here=start; // 把 start 作为当前的 here
            order.put(start.name,start); // 按新的先后顺序放入 start
            for (int i=0;i<here.lines.size();i++) { // 用 i 逐项遍历 here 的指令
                Matcher call=QUICK_CALL.matcher(here.lines.get(i)); // 尝试匹配调用点
                if (!call.matches()) continue; // 如果没有匹配到调用点，就跳过这一项
                InnerLoop f=shortCalls.get(call.group(2)); // 查找可以在调用处展开的短循环
                if (f==null || f.code.size()>budget) continue; // 如果 f 还没确定或 f.code 的数量大于 budget，就跳过这一项
                String[] args=call.group(3).split(", "); // 把参数列表拆成单个参数
                if (args.length!=f.arity) continue; // 如果 args.length 不等于 f.arity，就跳过这一项
                Map<String,String> names=new LinkedHashMap<>(); // 建表记录原名和新值的对应关系
                for (int j=0;j<args.length;j++) { // 用下标 j 遍历 args 的各项
                    if (!args[j].matches("(i32|ptr) (%\\w+|@global\\.\\w+|-?\\d+)")) break; // 如果 args[j] 不符合给定格式，就停止这次查找
                    names.put("%arg"+j,args[j].substring(4)); // 记住原名字对应的新值，改写后续引用时直接查表
                } // 本轮处理完，更新 j 再检查循环条件
                if (names.size()!=args.length) continue; // 如果原名和新值的对应关系的数量不等于 args.length，就跳过这一项
                budget-=f.code.size(); // 从剩余的额度中扣除本次用量
                String seed=names.get("%arg"+f.slot); // 查出原结果在替换表里对应的新值
                String key=Integer.toString(ir.nextOptimized++); // 把 Integer 转成文本，方便拼到 IR 里
                BasicBlock later=new BasicBlock("p6cont"+key); // 新建保存 later 路径指令的基本块
                later.lines.addAll(here.lines.subList(i+1,here.lines.size())); // 把这段指令接到 later 块
                for (String dst:successors(here)) { // 沿块末跳转逐个检查后继块
                    List<String> phis=blocks.get(dst).lines; // 取出 blocks.get(dst) 中待处理的指令列表
                    for (int j=0;j<phis.size() && phis.get(j).contains(" = phi ");j++) // 只修正后继块开头连续的 phi，其他指令不用改来源
                        phis.set(j,phis.get(j).replace(", %"+here.name+" ]",", %"+later.name+" ]")); // 把改写后的内容放回合流值及其输入的对应位置
                } // 对 dst 的处理结束，继续看下一项
                here.lines=new ArrayList<>(here.lines.subList(0,i)); // 只保留这个基本块中仍需要的那段指令
                BasicBlock more=new BasicBlock("p6repeat"+key); // 新建保存 more 路径指令的基本块
                boolean first=f.writes; // 取出 f.writes，作为首项
                names.put(f.state,first?seed:ir.fresh()); // 记住原名字对应的新值，改写后续引用时直接查表
                for (String line:f.code) { // 从 f.code 中逐个取出 line
                    int at=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
                    if (at>0) names.put(line.substring(0,at),ir.fresh()); // 若 at 大于 0，就为这份副本中的结果分配新名字，避免和原定义冲突
                } // 对 line 的处理结束，继续看下一项
                String next=renameValues(f.next,names); // 按新旧名字对照表改写当前用到的名字
                String answer=renameValues(f.answer,names); // 按新旧名字对照表改写当前用到的名字
                List<String> code=first?here.lines:more.lines; // 标记 first 为真时取 here 的指令，否则取是否继续的指令
                if (!first) { // 这里处理标记 first 为假的情况
                    here.lines.add("br label %"+more.name); // 让当前块直接跳到 more
                    code.add(names.get(f.state)+" = phi i32 [ "+seed+", %"+here.name+" ], [ "+next+", %"+more.name+" ]"); // 为每条来边列出对应的值，运行时只取其中一个
                } // 这个分支到这里结束
                for (String line:f.code) code.add(renameValues(line,names)); // 从 f.code 中逐个取出 line，复制这条指令，同时换成当前路径的新名字
                code.add("br i1 "+names.get(f.test)+", label %"+(f.again?more.name:later.name) // 按条件把控制流接到真、假两个目标
                        +", label %"+(f.again?later.name:more.name)); // 依据原来回跳的方向选择继续执行还是走后续代码
                if (first) { // 这里处理标记 first 为真的情况
                    args[f.slot]="i32 "+next; // 把各部分拼成 slot] 所需的文本
                    String r=ir.emit(more.lines,"call i32 @"+call.group(2)+"("+String.join(", ",args)+")"); // 在新 IR 中调用 call.group
                    more.lines.add("br label %"+later.name); // 让当前块直接跳到 later
                    deferred.add(more); // 把 more 加入 deferred
                    later.lines.add(0,call.group(1)+" = phi i32 [ "+answer+", %"+here.name+" ], [ "+r+", %"+more.name+" ]"); // 为每条来边列出对应的值，运行时只取其中一个
                } else { // 另一种方案需要把循环整体插入调用者
                    order.put(more.name,more); // 按新的先后顺序放入 more
                    later.lines.add(0,call.group(1)+" = add i32 "+answer+", 0"); // 加零让值保持不变，同时保留原来的结果名
                } // 另一种情况也处理完毕
                order.put(later.name,later); // 按新的先后顺序放入 later
                here=later; // 把 later 作为当前的 here
                i=0; // 把 i 设为 0
            } // 本轮处理完，更新 i 再检查循环条件
        } // 对 start 的处理结束，继续看下一项
        for (BasicBlock b:deferred) order.put(b.name,b); // 从暂缓处理的指令中逐个取出 b，按新的先后顺序放入 b
        blocks.clear(); // 先清空旧的块表，马上按新顺序放回
        blocks.putAll(order); // 用新顺序重建块表
    } // insertShortLoops 处理完毕

    record InlineFunction(List<String> parameters, List<String> lines, String result) {} // 保存待内联的参数、指令序列和返回值

    void registerInline(String header, String body, Map<String, InlineFunction> candidates) { // 这里处理的是当前函数的定义。登记以后，后面读到的其他函数才能查到它
        Matcher signature = Pattern.compile("define i32 @([A-Za-z_][A-Za-z0-9_]*)\\((.*)\\) \\{").matcher(header); // 按指令格式识别函数名和形参
        if (!signature.matches()) return; // 如果没有匹配到模式 signature，就提前返回
        List<String> parameters = new ArrayList<>(); // 准备存放函数形参
        if (!signature.group(2).isEmpty()) for (String parameter : signature.group(2).split(", ")) { // 这里处理当前集合不为空的情况
            Matcher match = Pattern.compile("(?:i32|ptr) (%arg[0-9]+)").matcher(parameter); // 用这里的正则匹配 parameter
            if (!match.matches()) return; // 如果没有匹配到模式 match，就提前返回
            parameters.add(match.group(1)); // 按声明顺序收集形参名，后面逐个对应实参
        } // 对 parameter 的处理结束，继续看下一项
        List<String> statements = new ArrayList<>(); // 准备存放要复制的语句
        String result = null; // 暂时还没有找到结果
        int labels = 0; // 把 labels 设为 0
        for (String original : body.split("\n")) { // 把文本拆开，再逐项取出 original
            String line = original.trim(); // 去掉行首行尾的空白，便于匹配指令格式
            if (line.endsWith(":")) { labels++; continue; } // line 以“:”结尾时，把基本块标签加一，跳到下一轮
            if (line.startsWith("ret i32 ")) { result = line.substring(8); continue; } // 这条指令是整数返回时，把 result 改为 line.substring(8)
            if (line.startsWith("store i32 ")) { statements.add(line); continue; } // line 以“store i32”开头时，把当前项加入要复制的语句，跳到下一轮
            if (!line.contains(" = ") || (line.contains(" = call ") && !POWER.matcher(line).matches()) || line.contains(" = alloca ") // 检查幂函数调用的格式和操作数
                    || line.contains(" = phi ")) return; // 提前结束当前方法
            statements.add(line); // 把当前项加入要复制的语句
        } // 对 original 的处理结束，继续看下一项
        if (labels == 1 && statements.size() <= 24 && result != null) // 检查数量和结构限制
            candidates.put(signature.group(1), new InlineFunction(parameters, statements, result)); // 记下可供后面选择的候选项
    } // registerInline 处理完毕

    List<String> inlineCalls(String body, Map<String, InlineFunction> candidates) { // 绑定实参、重命名临时值并展开合适的调用
        List<String> result = new ArrayList<>(); // 按原顺序收集结果，稍后统一返回或写回
        Map<String, String> aliases = new LinkedHashMap<>(); // 建表记录旧名字对应的替代值
        int budget = 256; // 预算按当前调用者计算，防止把很多个小函数合起来后代码变得太长
        for (String original : body.split("\n")) { // 把文本拆开，再逐项取出 original
            String line = original.trim(); // 去掉行首行尾的空白，便于匹配指令格式
            Matcher call = Pattern.compile("(%[A-Za-z0-9_]+) = call i32 @([A-Za-z_][A-Za-z0-9_]*)\\((.*)\\)").matcher(line); // 按指令格式识别函数调用及传入的参数
            InlineFunction function = call.matches() ? candidates.get(call.group(2)) : null; // 这里看到的是一条 call，用被调函数名去查之前登记的模板
            if (function == null || function.lines().size() > budget) { result.add(line); continue; } // 检查数量和结构限制
            String[] arguments = call.group(3).isEmpty() ? new String[0] : call.group(3).split(", "); // 按“call.group(3) 为空”的判断结果选择 arguments 的取值
            if (arguments.length != function.parameters().size()) { result.add(line); continue; } // 检查数量和结构限制
            Map<String, String> names = new LinkedHashMap<>(); // 建表记录原名和新值的对应关系
            for (int i = 0; i < arguments.length; i++) // 先把被调函数的形参换成这次调用给出的实参
                names.put(function.parameters().get(i), arguments[i].substring(arguments[i].lastIndexOf(' ') + 1)); // 记住原名字对应的新值，改写后续引用时直接查表
            for (String instruction : function.lines()) if (instruction.contains(" = ")) // 同一个函数可能内联多次，每复制一次都要给内部结果换新名字
                names.put(instruction.substring(0, instruction.indexOf(" = ")), ir.fresh()); // 为这份副本中的结果分配新名字，避免和原定义冲突
            for (String instruction : function.lines()) result.add(renameValues(instruction, names)); // 逐行检查 function.lines()，复制这条指令，同时换成当前路径的新名字
            aliases.put(call.group(1), renameValues(function.result(), names)); // 原来接收 call 结果的名字，以后就指向展开后的返回值
            budget -= function.lines().size(); // 从剩余的额度中扣除本次用量
        } // 对 original 的处理结束，继续看下一项
        List<String> rewritten = new ArrayList<>(); // 准备存放改写后的指令
        for (String line : result) rewritten.add(ir.flow.replaceValues(line, aliases)); // 所有调用都处理完，再把后面还在使用旧名字的指令一起改掉
        return rewritten; // 把 inlineCalls 得到的结果交回调用者
    } // inlineCalls 处理完毕

} // CallOptimizer 的定义到这里结束

final class CallSpecializer { // 按常量实参复用或生成特化函数
    private static final Pattern SIG=Pattern.compile("define i32 @(\\w+)\\((.*)\\) \\{"); // 定义正则，后面用来识别函数签名
    private static final Pattern CALL=Pattern.compile("%\\w+ = call i32 @(\\w+)\\((.*)\\)"); // 定义正则，后面用来识别函数调用
    private static final Pattern ARG=Pattern.compile("%arg\\d+"); // 定义正则，后面用来识别参数
    private record Template(String parameters,List<String> body,int fresh,Set<String> useful) {} // 保存形参签名、函数体和可特化参数集合
    private record Key(String name,Map<String,String> constants) {} // 用函数名与常量实参映射唯一标识副本
    record Copy(String symbol,String header,List<String> lines,int fresh) {} // 保存新符号、函数头、函数体及编号起点
    private final Map<String,Template> known=new LinkedHashMap<>(); // 按函数名保存特化模板，常量实参确定后从这里取原函数体
    private final Map<Key,Copy> copies=new LinkedHashMap<>(); // 建表记录已经生成的特化副本
    private int remaining=360; // 把剩余数量设为 360
    private final ScalarCalls scalar; // 特化后沿用原函数的标量调用信息
    CallSpecializer(ScalarCalls scalar) { this.scalar=scalar; } // 连接标量调用分析，供新副本继承信息

    Collection<Copy> generated() { return copies.values(); } // 枚举后续需要写回模块的函数副本

    void register(String header,List<String> lines,int fresh) { // 登记函数模板以及有特化价值的形参
        Matcher m=SIG.matcher(header); // 尝试匹配函数签名
        if (!m.matches() || lines.size()>75 || m.group(2).isEmpty()) return; // 如果没有匹配到函数签名或指令的数量大于 75 或 m.group(2) 为空，就提前返回
        Set<String> useful=new HashSet<>(); // 用集合记录能用于特化的参数
        for (String s:lines) { // 逐行扫描这段指令
            if (s.contains(" = call ") || s.contains(" = alloca ")) return; // 如果 s 中有 “= call”或 s 中有 “= alloca”，就提前返回
            if (!s.contains(" = srem ") && !s.contains(" = sdiv ") && !s.contains(" = mul ") // 检查合流时各个输入的来源
                    && !s.contains(" = icmp ") && !s.contains(" = phi i32 ")) continue; // 跳过本轮剩下的代码，继续下一轮
            Matcher arg=ARG.matcher(s); // 尝试匹配参数
            while (arg.find()) useful.add(arg.group()); // 在这条指令里继续查找参数
        } // 对 s 的处理结束，继续看下一项
        if (!useful.isEmpty()) known.put(m.group(1),new Template(m.group(2),lines,fresh,useful)); // 至少有一个值得特化的形参才登记函数体、下个编号和参数位置
    } // register 处理完毕

    String rewrite(String line) { // 例如 f(x, 8) 和 f(y, 8) 在固定同一参数时可以共享一个特化版本
        Matcher m=CALL.matcher(line); // 尝试匹配函数调用
        if (!m.matches()) return line; // 如果没有匹配到函数调用，就保留原指令
        String name=m.group(1); // 取第 1 组内容作为结果名
        Template t=known.get(name); // 查询 name 已经推算出的上下界
        if (t==null) return line; // t 还没确定时，保留原指令
        String[] actual=m.group(2).split(", "); // 把参数列表拆成单个参数
        Map<String,String> constants=new LinkedHashMap<>(); // 建表记录已知常量
        for (int i=0;i<actual.length;i++) { // 用下标 i 遍历 actual 的各项
            String key="%arg"+i; // 把区分不同输入所需的信息拼成查找键
            if (actual[i].matches("i32 -?\\d+") && t.useful.contains(key)) constants.put(key,actual[i].substring(4)); // 若 actual[i] 符合给定格式且 t.useful 中有 key，就记下已知常量，按 key 查找
        } // 本轮处理完，更新 i 再检查循环条件
        if (constants.isEmpty()) return line; // 如果已知常量为空，就保留原指令
        Key key=new Key(name,constants); // 用函数名与常量实参映射唯一标识副本
        Copy copy=copies.get(key); // 查找已经生成的特化副本，用 key 定位
        if (copy==null) { // 这里处理 copy 还没确定的情况
            if (t.body.size()>remaining || copies.size()>=12) return line; // 如果 t.body 的数量大于 remaining 或已经生成的特化副本的数量至少为 12，就保留原指令
            remaining-=t.body.size(); // 扣减 remaining
            String symbol="@p6.spec."+copies.size(); // 把各部分拼成符号名
            scalar.copy(name,symbol); // 让特化副本继承已有的函数分类
            String header="define internal i32 "+symbol+"("+t.parameters+") {"; // 把各部分拼成头部
            List<String> lines=new ArrayList<>(); // 准备存放指令文本
            for (String s:t.body) lines.add(IR.renameValues(s,constants)); // 从 t.body 中逐个取出 s，复制这条指令，同时换成当前路径的新名字
            copy=new Copy(symbol,header,lines,t.fresh); // 保存新符号、函数头、函数体及编号起点
            copies.put(key,copy); // 记下已经生成的特化副本，按 key 查找
        } // 这个分支到这里结束
        return line.replace("@"+name+"(",copy.symbol+"("); // 只替换调用的函数名，调用结果名和参数格式保持不变
    } // rewrite 处理完毕
} // CallSpecializer 的定义到这里结束

final class ScalarCalls { // 为其他优化提供纯调用、读依赖和复用信息
    private static final Pattern SIGNATURE=Pattern.compile("define i32 @(\\w+)\\((.*)\\) \\{"); // 定义正则，后面用来识别函数头
    private static final Pattern CALL=Pattern.compile("call i32 @([\\w.]+)\\(.*\\)"); // 定义正则，后面用来识别函数调用
    private final Set<String> pure=new HashSet<>(Set.of("__spl_pow")); // 复制 Set.of("__spl_pow")，后面的修改只影响这份副本
    private static final Pattern GLOBAL=Pattern.compile("@global\\.[\\w]+"); // 定义正则，后面用来识别全局对象
    private final Map<String,Set<String>> readers=new HashMap<>(); // 建表记录使用读取结果的位置
    private final Set<String> looping=new HashSet<>(); // 用集合记录参与循环的项

    private static String target(String rhs) { // 从可分析的调用指令提取目标函数名
        if (!rhs.startsWith("call i32 @") || rhs.contains("undef") || rhs.contains("poison")) return ""; // 检查是否存在影响结果的调用
        Matcher c=CALL.matcher(rhs); // 尝试匹配函数调用
        return c.matches()?c.group(1):""; // 匹配到调用就取出被调函数名，其他表达式返回空串
    } // target 处理完毕

    boolean accepts(String rhs) { // 判断调用是否属于已知纯函数
        return rhs.startsWith("call ") && pure.contains(target(rhs)); // 判断这条指令是调用且 pure 中有 target(rhs)
    } // accepts 处理完毕

    void copy(String name,String symbol) { // 让特化副本继承已有的函数分类
        if (pure.contains(name)) pure.add(symbol.substring(1)); // 若 pure 中有 name，就收集已确认无副作用的函数，留给后面统一处理
        if (looping.contains(name)) looping.add(symbol.substring(1)); // 若 looping 中有 name，就收集参与循环的项，留给后面统一处理
        if (regions.containsKey(name)) regions.put(symbol.substring(1),regions.get(name)); // 若 regions 中有 name，就记下访问的内存区域
        if (readers.containsKey(name)) readers.put(symbol.substring(1),readers.get(name)); // 若 readers 中有 name，就记下使用读取结果的位置
    } // copy 处理完毕

    private void memorySummary(String name,List<String> lines) { // 汇总被调函数涉及的内存读取
        Set<String> observed=new LinkedHashSet<>(); // 用集合记录中途会被读取的值
        for (String s:lines) { // 逐行扫描这段指令
            if (s.contains("store ") || s.contains("alloca ") || s.contains("undef") // 检查是否涉及额外的内存分配
                    || s.contains("poison") || s.contains("freeze ")) return; // 提前结束当前方法
            Matcher memory=GLOBAL.matcher(s); // 尝试匹配全局对象
            while (memory.find()) observed.add(memory.group()); // 在这条指令里继续查找全局对象
            int at=s.indexOf(" = call "); // 查找“= call”首次出现的位置
            if (at<0) continue; // 没有等号就没有新的定义，继续看下一条
            String callee=target(s.substring(at+3)); // 从可分析的调用指令提取目标函数名
            if (callee.equals(name) || pure.contains(callee)) continue; // 如果 callee 与 name 相同或 pure 中有 callee，就跳过这一项
            if (!readers.containsKey(callee)) return; // 如果 readers 中没有 callee，就提前返回
            observed.addAll(readers.get(callee)); // 将 readers.get(callee) 一起加入 observed
        } // 对 s 的处理结束，继续看下一项
        readers.put(name,observed); // 记下使用读取结果的位置，按 name 查找
    } // memorySummary 处理完毕

    boolean readOnly(String rhs) { // 判断当前调用是否只读已知对象
        String name=target(rhs); // 从可分析的调用指令提取目标函数名
        return pure.contains(name) || readers.containsKey(name); // 判断 pure 中有 name 或 readers 中有 name
    } // readOnly 处理完毕

    boolean stable(String rhs,MemoryFlow memory,Collection<String> writes) { // 检查相关内存是否可能被循环中的写入改变
        Set<String> globals=readers.get(target(rhs)); // 查找使用读取结果的位置
        if (globals==null) return false; // globals 还没确定时，返回假
        if (writes.isEmpty()) return true; // 如果写入信息为空，就返回真
        Set<String> roots=new HashSet<>(globals); // 复制全局对象信息，后面的修改只影响这份副本
        String args=rhs.substring(rhs.indexOf('(')+1,rhs.length()-1); // 从 rhs 截出后面要分析的部分
        for (String arg:args.split(", ")) if (arg.startsWith("ptr ")) { // 把文本拆开，再逐项取出 arg
            String p=arg.substring(4); // 从 arg 截出后面要分析的部分
            if (!p.matches("[%@][\\w.$]+")) return false; // 如果 p 不符合给定格式，就返回假
            roots.add(memory.root(p)); // 把 memory.root(p) 加入 roots
        } // 这个分支到这里结束
        for (String p:roots) for (String write:writes) // 从地址所属的原始对象中逐个取出 p
            if (!memory.separate(p,memory.root(write))) return false; // 如果 separate 的检查未通过，就返回假
        return true; // 返回真，表示这个条件成立
    } // stable 处理完毕

    void register(String header,List<String> lines) { // 这里登记调用会读哪些数据、能否复用，和保存内联函数体是两件事
        Matcher signature=SIGNATURE.matcher(header); // 尝试匹配函数头
        if (!signature.matches()) return; // 如果没有匹配到函数头，就提前返回
        String name=signature.group(1); // 取第 1 组内容作为结果名
        memorySummary(name,lines); // 汇总被调函数涉及的内存读取
        if (signature.group(2).contains("ptr") || signature.group(2).contains("%struct.")) return; // 形参里有指针或结构体时，不按简单标量调用分析
        Region region=Region.find(lines); // 在函数体里找符合条件的代码区域，再决定如何登记
        if (region!=null) regions.put(name,region); // 若 region 已经有值，就记下访问的内存区域，按 name 查找
        for (String s:lines) { // 逐行扫描这段指令
            if (s.contains("undef") || s.contains("poison")) return; // 如果 s 中有 “undef”或 s 中有 “poison”，就提前返回
            if (s.endsWith(":") || s.startsWith("br ") || s.startsWith("ret i32 ")) continue; // 出现“s 以“:”结尾”等情况之一就跳到下一轮
            int at=s.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            if (at<0) return; // 如果这行没有定义新值，就提前返回
            String rhs=s.substring(at+3); // 跳过等号和空格，只保留右侧的计算内容
            if (rhs.startsWith("call ")) { // 这里处理这条指令是调用的情况
                String callee=target(rhs); // 从可分析的调用指令提取目标函数名
                if (!callee.equals(name) && !pure.contains(callee)) return; // 如果 callee 与 name 不同且 pure 中没有 callee，就提前返回
            } else if (!(IR.BINARY.matcher(rhs).matches() || rhs.startsWith("phi i32 ") // 检查合流时各个输入的来源
                    || rhs.startsWith("select i1 ") || rhs.startsWith("icmp ") || rhs.startsWith("zext ") // 选择、比较等简单运算可以继续分析
                    || rhs.startsWith("and ") || rhs.startsWith("or ") || rhs.startsWith("xor ") // 按位运算也可以继续追踪输入的来源
                    || rhs.startsWith("ashr ") || rhs.startsWith("lshr "))) return; // 提前结束当前方法
        } // 对 s 的处理结束，继续看下一项
        pure.add(name); // 把 name 加入 pure
        Set<String> labels=new HashSet<>(); // 用集合记录基本块标签
        boolean cycle=false; // 把 cycle 标为假
        for (String line:lines) { // 逐行扫描这段指令
            if (line.contains(" = call i32 @"+name+"(")) return; // 检查是否存在影响结果的调用，满足条件时提前返回
            if (line.endsWith(":")) labels.add("%"+line.substring(0,line.length()-1)); // 若 line 以“:”结尾，就收集基本块标签，留给后面统一处理
            else if (line.startsWith("br ")) { // 这里处理这条指令是跳转的情况
                Matcher label=IR.REGISTER.matcher(line); // 用 IR.REGISTER 匹配 line
                while (label.find()) cycle|=labels.contains(label.group()); // 在这条指令里继续查找 label 的匹配项
            } // 这个分支到这里结束
        } // 对 line 的处理结束，继续看下一项
        if (cycle) looping.add(name); // 若标记 cycle 为真，就把 name 加入 looping
    } // register 处理完毕

    private final Map<String,Region> regions=new HashMap<>(); // 建表记录访问的内存区域
    private record Region(List<String> prefix,List<String> body,List<String> suffix,String output,String exit) { // 记录可复用代码区域的边界和输出
        static Region find(List<String> lines) { // 从函数体中定位可拆出的计算区域
            if (lines.size()<9 || lines.size()>80 || !lines.get(0).equals("entry:") // 检查块中指令数量和结构
                    || !lines.get(lines.size()-1).startsWith("ret i32 ")) return null; // 没有找到合适的结果，交给调用者尝试其他办法
            int start=-1,end=-1; // 暂时还没有找到候选区域的起止位置
            boolean hasEffect=false; // 把 hasEffect 标为假
            for (int i=1;i<lines.size();i++) { // 用 i 逐项遍历指令
                String text=lines.get(i); // 取出指令中下标为 i 的那一行
                if (text.contains("undef") || text.contains("poison") || text.contains("alloca ") // 检查是否涉及额外的内存分配
                        || text.contains("call ") || text.contains("freeze ")) return null; // 没有找到合适的结果，交给调用者尝试其他办法
                hasEffect|=text.startsWith("store ") || text.contains(" = load "); // 把这项标记合并到 hasEffect
                if (text.endsWith(":")) { // 这里处理 text 以“:”结尾的情况
                    if (!text.matches("b[0-9]+:")) return null; // 如果 text 不符合给定格式，就返回 null
                    if (start<0) start=i-1; // 若 start 小于 0，就用 i 减去 1，算出起点
                    end=i; // 把 i 作为终点
                } // 这个分支到这里结束
            } // 本轮处理完，更新 i 再检查循环条件
            if (!hasEffect || start<1 || end<=start || !lines.get(start).startsWith("br label ") // 检查合流时各个输入的来源
                    || lines.get(end+1).contains(" = phi ")) return null; // 没有找到合适的结果，交给调用者尝试其他办法
            List<String> middle=lines.subList(start,end+1); // 取出当前需要处理的那一段指令
            Set<String> inside=new HashSet<>(Set.of("%entry")), live=new HashSet<>(); // 分别记录循环内部的成员、仍然需要的值
            boolean cycle=false; // 把 cycle 标为假
            for (String line:middle) { // 从 middle 中逐个取出 line
                int at=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
                if (at<0) { // 这里处理这行没有定义新值的情况
                    if (line.endsWith(":")) inside.add("%"+line.substring(0,line.length()-1)); // 若 line 以“:”结尾，就收集循环内部的成员，留给后面统一处理
                    else if (!line.startsWith("br ")) return null; // 如果这条指令不是跳转，就返回 null
                } else { // 继续检查不属于前面几种情况的表达式
                    String rhs=line.substring(at+3); // 跳过等号和空格，只保留右侧的计算内容
                    if (!(rhs.startsWith("phi i32 ") || IR.BINARY.matcher(rhs).matches() // 检查合流时各个输入的来源
                            || rhs.startsWith("icmp ") || rhs.startsWith("select i1 ") || rhs.startsWith("zext ") // 允许没有额外副作用的比较和选择等指令
                            || rhs.startsWith("and ") || rhs.startsWith("or ") || rhs.startsWith("xor "))) return null; // 没有找到合适的结果，交给调用者尝试其他办法
                    cycle|=rhs.startsWith("phi i32 "); // 把这项标记合并到 cycle
                    inside.add(line.substring(0,at)); // 收集循环内部的成员，留给后面统一处理
                    if (rhs.startsWith("phi i32 ")) live.add(line.substring(0,at)); // 若 rhs 以“phi i32”开头，就收集仍然需要的值，留给后面统一处理
                } // 这个分支到这里结束
            } // 对 line 的处理结束，继续看下一项
            if (!cycle) return null; // 如果标记 cycle 为假，就返回 null
            for (String line:middle) { // 从 middle 中逐个取出 line
                Matcher m=IR.REGISTER.matcher(line); // 用 IR.REGISTER 匹配 line
                while (m.find()) if (!inside.contains(m.group()) && !m.group().matches("%arg[0-9]+")) return null; // 在这条指令里继续查找 m 的匹配项
            } // 对 line 的处理结束，继续看下一项
            List<String> suffix=lines.subList(end+1,lines.size()); // 取出当前需要处理的那一段指令
            String output=null; // 先用 null 表示 output 还没确定
            for (String line:suffix) { // 从 suffix 中逐个取出 line
                Matcher m=IR.REGISTER.matcher(line); // 用 IR.REGISTER 匹配 line
                while (m.find()) if (inside.contains(m.group())) { // 在这条指令里继续查找 m 的匹配项
                    if (!live.contains(m.group()) || output!=null && !output.equals(m.group())) return null; // 检查是否包含需要检查的内容，有一项不合要求就返回 null
                    output=m.group(); // 从匹配结果中取出 m 匹配的内容
                } // 这个分支到这里结束
            } // 对 line 的处理结束，继续看下一项
            String last=lines.get(end); // 取出指令中下标为 end 的那一行
            return output==null?null:new Region(List.copyOf(lines.subList(1,start)),List.copyOf(middle), // 记录可复用代码区域的边界和输出，条件不符就留空
                    List.copyOf(suffix),output,last.substring(0,last.length()-1)); // 保留后半段指令、输出名和末尾需要恢复的内容
        } // find 处理完毕
    } // Region 的定义到这里结束

    private record Site(String call,long lo,long width,long bottom,long height) { // 描述调用点和一维或二维参数范围
        long count() { return width*height; } // 计算结果表所需的元素数量
    } // Site 的定义到这里结束

    private final Map<Site,String> symbols=new LinkedHashMap<>(); // 建表记录符号信息
    private final StringBuilder definitions=new StringBuilder(); // 准备拼接要输出的文本
    private int available=98304; // 把 available 设为 98304
    String definitions() { return definitions.toString(); } // 返回已生成的辅助函数和数据定义

    String reuse(String line,Map<String,IR.Span> bounds) { // 依据实参区间决定是否改用查表封装
        int at=line.indexOf(" = call i32 @"); // 查找“= call i32 @”首次出现的位置
        if (at<0) return line; // 如果这行没有定义新值，就保留原指令
        String call=line.substring(at+3); // 跳过等号和空格，只保留右侧的计算内容
        String name=target(call); // 从可分析的调用指令提取目标函数名
        if (!looping.contains(name) && !regions.containsKey(name)) return line; // 如果 looping 中没有 name 且 regions 中没有 name，就保留原指令
        Map<String,String> args=new LinkedHashMap<>(); // 建表记录实参对应关系
        List<String> actual=new ArrayList<>(); // 准备存放实际参数
        long[] lower={0,0},count={1,1}; // 每个维度先按下界 0、只有一个值来初始化
        for (String arg:call.substring(call.indexOf('(')+1,call.length()-1).split(", ")) { // 把文本拆开，再逐项取出 arg
            if (!arg.startsWith("i32 ")) return line; // 如果 arg 不以“i32”开头，就保留原指令
            String x=arg.substring(4); // 从 arg 截出后面要分析的部分
            if (IR.constant(x)!=null || args.containsKey(x)) continue; // 如果 x 的整数值已经有值或 args 中有 x，就跳过这一项
            int j=args.size(); // 统计实参的数量
            if (j>=2 || !x.startsWith("%")) return line; // 如果 j 至少为 2 或 x 不是局部名字，就保留原指令
            IR.Span span=IR.Span.get(bounds,x); // 从 IR.Span 中查 bounds 对应的值
            lower[j]=span.lo(); // 取这个范围的下界
            count[j]=span.hi()-span.lo()+1; // 闭区间的长度要把两端都算进去，所以加 1
            if (count[j]<2 || count[j]>49152) return line; // 如果 count[j] 小于 2 或 count[j] 大于 49152，就保留原指令
            args.put(x,j==0?"%x":"%y"); // 记下实参对应关系，按 x 查找
            actual.add(arg); // 把 arg 加入 actual
        } // 对 arg 的处理结束，继续看下一项
        if (args.isEmpty() || count[0]*count[1]>49152) return line; // 如果实参为空或 count[0]*count[1] 大于 49152，就保留原指令
        Site key=new Site(IR.renameValues(call,args),lower[0],count[0],lower[1],count[1]); // 描述调用点和一维或二维参数范围
        String symbol=symbols.get(key); // 查找符号信息，用 key 定位
        if (symbol==null) { // 这里处理 symbol 还没确定的情况
            if (key.count()>available || symbols.size()>=8) return line; // 如果 key.count() 大于 available 或符号信息的数量至少为 8，就保留原指令
            symbol="@p6.reuse."+symbols.size(); // 把各部分拼成符号名
            available-=(int)key.count(); // 扣减 available
            symbols.put(key,symbol); // 记下符号信息，按 key 查找
            declare(symbol,key,regions.get(name)); // 为受限的参数空间生成结果表和访问函数
        } // 这个分支到这里结束
        return line.substring(0,at)+" = call i32 "+symbol+"("+String.join(", ",actual)+")"; // 保留原来的结果名，改为调用准备好的复用函数
    } // reuse 处理完毕

    private void declare(String symbol,Site key,Region r) { // 为受限的参数空间生成结果表和访问函数
        String table=symbol+".values",type="["+key.count()+" x i64]"; // 给结果表命名，表中每个键占一个 i64 位置
        List<String> code=new ArrayList<>(); // 准备存放将要生成的指令
        String params=key.height>1?"i32 %x, i32 %y":"i32 %x"; // 根据条件在 “i32 %x, i32 %y” 和 “i32 %x” 中选一个
        code.add(table+" = internal global "+type+" zeroinitializer, align 8"); // 按 IR 格式写出这一行内容
        code.add("define internal i32 "+symbol+"("+params+") {"); // 按 IR 格式写出这一行内容
        code.add("entry:"); // 按 IR 格式写出这一行内容
        if (key.height>1) { // 这里处理 key.height 大于 1 的情况
            code.add("%u = sub i32 %x, "+key.lo); // 用左边的值减去右边的值
            code.add("%v = sub i32 %y, "+key.bottom); // 用左边的值减去右边的值
            code.add("%okx = icmp ult i32 %u, "+key.width); // 按无符号数判断左边是否小于右边
            code.add("%oky = icmp ult i32 %v, "+key.height); // 按无符号数判断左边是否小于右边
            code.add("%in = and i1 %okx, %oky"); // 按位与留下两边共同为 1 的位
            code.add("%row = mul i32 %v, "+key.width); // 把两项相乘
            code.add("%off = add i32 %row, %u"); // 把两项加起来
        } else { // 多个参数时要把它们的位置合成一个表下标
            code.add("%off = sub i32 %x, "+key.lo); // 用左边的值减去右边的值
            code.add("%in = icmp ult i32 %off, "+key.width); // 按无符号数判断左边是否小于右边
        } // 这个分支到这里结束
        code.add("br i1 %in, label %check, label %outside"); // 按条件把控制流接到真、假两个目标
        code.add("check:"); // 按 IR 格式写出这一行内容
        Map<String,String> names=new HashMap<>(); // 建表记录原名和新值的对应关系
        if (r!=null) { // 这里处理 r 已经有值的情况
            String[] args=key.call.substring(key.call.indexOf('(')+1,key.call.length()-1).split(", "); // 把参数列表拆成单个参数
            for (int i=0;i<args.length;i++) names.put("%arg"+i,args[i].substring(4)); // 用下标 i 遍历 args 的各项
            for (String line:r.prefix) code.add(IR.renameValues(line,names)); // 从 r.prefix 中逐个取出 line，复制这条指令，同时换成当前路径的新名字
            names.put("%entry","%new"); // 登记替换关系，后面用 “%new” 代替 “%entry”
        } // 这个分支到这里结束
        code.add("%addr = getelementptr "+type+", ptr "+table+", i32 0, i32 %off"); // 按元素类型和下标算地址，暂时不读写内存
        code.add("%word = load i64, ptr %addr, align 8"); // 从算好的地址读出保存的值
        code.add("%hit = icmp ne i64 %word, 0"); // 检查两边是否不同
        code.add("br i1 %hit, label %known, label %new"); // 按条件把控制流接到真、假两个目标
        code.add("known:"); // 按 IR 格式写出这一行内容
        code.add("%value = trunc i64 %word to i32"); // 截去高位，只保留目标类型容得下的低位
        code.add(r==null?"ret i32 %value":"br label %resume"); // 生成跳转，接到下一段执行路径
        code.add("new:"); // 按 IR 格式写出这一行内容
        String result=r==null?"%result":r.output; // r 还没确定时取 “%result”，否则取 r.output
        if (r==null) code.add("%result = "+key.call); // 若 r 还没确定时，按 IR 格式写出这一行内容
        else for (String line:r.body) code.add(IR.renameValues(line,names)); // 从 r.body 中逐个取出 line，复制这条指令，同时换成当前路径的新名字
        code.add("%wide = zext i32 "+result+" to i64"); // 高位补零，把 result 从 i32 转为 i64
        code.add("%tag = or i64 %wide, 4294967296"); // 用按位或合并位标记
        code.add("store i64 %tag, ptr %addr, align 8"); // 把这次更新的结果写回目标地址
        if (r==null) code.add("ret i32 %result"); // 若 r 还没确定时，让生成的函数返回结果
        else { // 没有命中可用结果时，沿原计算路径继续处理
            code.add("br label %resume"); // 生成跳转，接到下一段执行路径
            code.add("resume:"); // 按 IR 格式写出这一行内容
            code.add("%chosen = phi i32 [ %value, %known ], [ "+result+", %"+r.exit+" ]"); // 为每条来边列出对应的值，运行时只取其中一个
            names.put(r.output,"%chosen"); // 登记替换关系，后面用 “%chosen” 代替 r.output
            for (String line:r.suffix) code.add(IR.renameValues(line,names)); // 从 r.suffix 中逐个取出 line，复制这条指令，同时换成当前路径的新名字
        } // 这个分支到这里结束
        code.add("outside:"); // 按 IR 格式写出这一行内容
        code.add("%uncached = "+key.call); // 按 IR 格式写出这一行内容
        code.add("ret i32 %uncached"); // 让生成的函数返回结果
        code.add("}"); // 按 IR 格式写出这一行内容
        for (String line:code) { // 逐行扫描这段指令
            if (!line.endsWith(":") && !line.startsWith("@") && !line.startsWith("define ") && !line.equals("}")) // 除标签和声明等特殊行外，普通指令需要缩进
                definitions.append("  "); // 把这一段文本接到已有输出后面
            definitions.append(line).append('\n'); // 把这一段文本接到已有输出后面
        } // 对 line 的处理结束，继续看下一项
        definitions.append('\n'); // 把这一段文本接到已有输出后面
    } // declare 处理完毕
} // ScalarCalls 的定义到这里结束

final class LeafCalls { // 对可识别的递归末端展开少量计算
    private static final Pattern SIG=Pattern.compile("define i32 @(\\w+)\\((i32 %arg\\d+(?:, i32 %arg\\d+){0,3})\\) \\{"); // 定义正则，后面用来识别函数签名
    private static final Pattern CALL=Pattern.compile("(%\\w+) = call i32 @(\\w+)\\((.+)\\)"); // 定义正则，后面用来识别函数调用
    private final Optimizer ir; // 保存共享的优化器，生成临时名和调用其他优化时用它
    LeafCalls(Optimizer ir) { this.ir=ir; } // 接入优化器上下文

    private boolean scalar(List<String> lines) { // 检查一段基例代码是否只有合适的标量计算
        if (lines.isEmpty() || !lines.get(lines.size()-1).startsWith("ret i32 ")) return false; // 如果指令为空或这条指令不是整数返回，就返回假
        for (String s:lines.subList(0,lines.size()-1)) { // 逐行检查计算部分，最后一条跳转单独处理
            int eq=s.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            if (eq<0 || s.contains("undef") || s.contains("poison")) return false; // 如果这行没有定义新值或 s 中有 “undef”或 s 中有 “poison”，就返回假
            String rhs=s.substring(eq+3); // 跳过等号和空格，只保留右侧的计算内容
            if (!BINARY.matcher(rhs).matches() && !COMPARE.matcher(rhs).matches() // 检查整数二元运算、整数比较的格式和操作数
                    && !rhs.startsWith("zext ") && !rhs.startsWith("select ")) return false; // 返回假，表示这个条件不成立
        } // 对 s 的处理结束，继续看下一项
        return true; // 返回真，表示这个条件成立
    } // scalar 处理完毕

    private String inlineTree(List<String> out,List<String> body,List<String> base, // 递归复制有限深度的调用树并替换参数
                              String condition,boolean leafTrue,int depth,Map<String,String> values, // 传入判断条件、哪一边直接返回、展开深度和名字对应表
                              String coordinate,List<String> steps) { // 用 coordinate 跟踪共同变化的参数，steps 收集生成的计算
        values.put(condition,Boolean.toString((depth==0)==leafTrue)); // 把这次算出的值记到 values，后面用同一名字就能取到
        for (String line:depth==0?base:body) { // 从 depth==0?base:body 中逐个取出 line
            if (line.startsWith("ret i32 ")) return renameValues(line.substring(8),values); // 如果这条指令是整数返回，就提前返回
            Matcher call=CALL.matcher(line); // 尝试匹配函数调用
            if (call.matches()) { // 匹配到函数调用，接着检查它的操作数
                Map<String,String> args=new LinkedHashMap<>(); // 建表记录实参对应关系
                String[] operands=call.group(3).split(", "); // 把参数列表拆成单个参数
                for (int j=0;j<operands.length;j++) // 用下标 j 遍历 operands 的各项
                    args.put("%arg"+j,renameValues(operands[j].substring(4),values)); // 记下实参对应关系
                if (coordinate!=null) args.put(coordinate,steps.get(steps.size()-depth)); // 若 coordinate 已经有值，就记下实参对应关系，按 coordinate 查找
                values.put(call.group(1),inlineTree(out,body,base,condition,leafTrue,depth-1,args,coordinate,steps)); // 把这次算出的值记到 values，后面用同一名字就能取到
            } else { // 其余普通指令按当前这一层的名字复制
                int eq=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
                String rhs=renameValues(line.substring(eq+3),values); // 按新旧名字对照表改写这一行的寄存器引用
                values.put(line.substring(0,eq),ir.emit(out,rhs)); // 把这次算出的值记到 values，后面用同一名字就能取到
            } // 这一类指令的匹配处理完成
        } // 对 line 的处理结束，继续看下一项
        throw new IllegalStateException("missing return"); // 走到末尾还没有返回值，说明预期的递归末端结构不完整
    } // inlineTree 处理完毕

    private List<String> levels(List<String> lines,List<String> body,List<String> base, // 推导递归步进，构造分层展开的代码
                                String condition,String test,String coordinate,boolean leafTrue, // 带入分支判断、递归变化量和哪一边是终点
                                int first,int arity,String common,int fanout) { // 记录起始位置、参数个数、公共值和一层会调用自身几次
        String advance=null; // 先用 null 表示 advance 还没确定
        for (String line:body.subList(0,body.size()-1)) { // 逐行检查计算部分，最后一条跳转单独处理
            if (CALL.matcher(line).matches()) continue; // 如果匹配到函数调用，就跳过这一项
            int eq=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            if (eq<=0 || line.contains("undef") || line.contains("poison")) return null; // 如果 eq 不超过 0 或 line 中有 “undef”或 line 中有 “poison”，就返回 null
            String rhs=line.substring(eq+3); // 跳过等号和空格，只保留右侧的计算内容
            if (!BINARY.matcher(rhs).matches() && !COMPARE.matcher(rhs).matches() // 检查整数二元运算、整数比较的格式和操作数
                    && !rhs.startsWith("zext ") && !rhs.startsWith("select ")) return null; // 没有找到合适的结果，交给调用者尝试其他办法
            if (line.substring(0,eq).equals(common)) advance=rhs; // 找到共同变化的那个值是怎样计算出来的
        } // 对 line 的处理结束，继续看下一项
        if (advance==null) return null; // advance 还没确定时，返回 null
        Matcher op=BINARY.matcher(advance); // 按整数二元运算的格式匹配，提取运算符和左右两项
        if (!op.matches() || !op.group(2).equals(coordinate)) return null; // 如果没有匹配到整数二元运算或左操作数与 coordinate 不同，就返回 null
        Integer k=constant(op.group(3)); // 检查右操作数能否直接读成整数常量
        if (k==null || !(op.group(1).equals("add") || op.group(1).equals("sub") // 检查运算类型和操作数
                || (op.group(1).equals("sdiv") && k>=2))) return null; // 没有找到合适的结果，交给调用者尝试其他办法
        int levels=0,cost=base.size()-1,remaining=840; // 先估算直接返回的成本，展开代码总预算从 840 开始
        for (int width=fanout;width<=16;width*=fanout) { // 循环变量 width 从 fanout 开始，width 不超过 16 时继续
            cost=body.size()-1-fanout+cost*fanout; // 每多展开一层，都要为所有子调用计算复制成本
            if (cost>remaining) break; // 如果 cost 大于 remaining，就停止这次查找
            remaining-=cost; // 扣减 remaining
            levels++; // 把 levels 加一
        } // 本轮处理完，更新 width 再检查循环条件
        if (levels<2) return null; // 如果 levels 小于 2，就返回 null
        List<String> result=new ArrayList<>(lines.subList(0,first)); // 把选中的这一段复制出来，单独改写
        String key=coordinate; // 把 coordinate 作为查找键
        List<String> steps=new ArrayList<>(); // 准备存放各步更新
        for (int depth=1;depth<=levels;depth++) { // 循环变量 depth 从 1 开始，depth 不超过 levels 时继续
            key=ir.emit(result,renameValues(advance,Map.of(coordinate,key))); // 换成这份副本的名字，再生成对应的指令
            steps.add(key); // 把 key 加入 steps
            String testHere=ir.emit(result,renameValues(test,Map.of(coordinate,key))); // 换成这份副本的名字，再生成对应的指令
            String id=ir.fresh().substring(1); // 从 ir.fresh() 截出编号
            String take="p6leaf"+id, next="p6deep"+id; // 为靠近递归终点和还要继续递归的路径分别起名
            result.add("br i1 "+testHere+", label %"+(leafTrue?take:next)+", label %"+(leafTrue?next:take)); // 按条件把控制流接到真、假两个目标
            result.add(take+":"); // 写入基本块标签，后面的指令从这里开始
            Map<String,String> args=new LinkedHashMap<>(); // 建表记录实参对应关系
            for (int j=0;j<arity;j++) args.put("%arg"+j,"%arg"+j); // 循环变量 j 从 0 开始，j 小于 arity 时继续
            String value=inlineTree(result,body,base,condition,leafTrue,depth,args,coordinate,steps); // 递归复制有限深度的调用树并替换参数
            result.add("ret i32 "+value); // 让生成的函数返回结果
            result.add(next+":"); // 写入基本块标签，后面的指令从这里开始
        } // 本轮处理完，更新 depth 再检查循环条件
        result.addAll(lines.subList(first,lines.size())); // 将选中的内容一起加入 result
        return result; // 把 levels 得到的结果交回调用者
    } // levels 处理完毕

    private static final Pattern TREE=Pattern.compile("define i32 @(\\w+)\\(((?:(?:ptr|i32) %arg\\d+, ){0,4}(?:ptr|i32) %arg\\d+)\\) \\{"); // 定义正则，后面用来识别递归函数头

    private List<Map<String,String>> childArguments(List<String> out,List<String> body, // 为每个子调用建立新的形参与实参映射
            String function,int arity,Map<String,String> values) { // 用函数名和参数个数核实递归调用，再按当前映射取实参
        List<Map<String,String>> all=new ArrayList<>(); // 新建 all 列表，按处理顺序存放结果
        for (String line:body.subList(0,body.size()-1)) { // 逐行检查计算部分，最后一条跳转单独处理
            int at=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            if (at<0 || line.contains("alloca ") || line.contains("phi ") || line.contains("undef") // 检查是否涉及额外的内存分配
                    || line.contains("poison") || line.contains("freeze ")) return null; // 没有找到合适的结果，交给调用者尝试其他办法
            Matcher call=CALL.matcher(line); // 尝试匹配函数调用
            if (call.matches()) { // 匹配到函数调用，接着检查它的操作数
                if (!call.group(2).equals(function)) return null; // 调用的不是当前函数，就不符合这里要找的递归模式
                String[] a=call.group(3).split(", "); // 把参数列表拆成单个参数
                if (a.length!=arity) return null; // 如果 a.length 不等于 arity，就返回 null
                Map<String,String> args=new LinkedHashMap<>(); // 建表记录实参对应关系
                for (int j=0;j<a.length;j++) { // 用下标 j 遍历 a 的各项
                    if (!a[j].startsWith("ptr ") && !a[j].startsWith("i32 ")) return null; // 如果 a[j] 不以“ptr”开头且 a[j] 不以“i32”开头，就返回 null
                    String v=a[j].substring(4),x=values.get(v); // 取出当前实参名，并查出它在这一层对应的值
                    if (x==null && constant(v)==null && !v.startsWith("@global.")) return null; // 如果 x 还没确定且 v 的整数值还没确定且 v 不以“@global.”开头，就返回 null
                    args.put("%arg"+j,x==null?v:x); // 记下实参对应关系
                } // 本轮处理完，更新 j 再检查循环条件
                all.add(args); // 把 args 加入 all
                continue; // 跳过本轮剩下的代码，继续下一轮
            } // 这一类指令的匹配处理完成
            String rhs=line.substring(at+3); // 跳过等号和空格，只保留右侧的计算内容
            if (rhs.startsWith("call ")) return null; // 如果这条指令是调用，就返回 null
            Matcher op=BINARY.matcher(rhs); // 按整数二元运算的格式匹配，提取运算符和左右两项
            if (!op.matches()) continue; // 如果没有匹配到整数二元运算，就跳过这一项
            Integer distance=constant(op.group(3)); // 检查右操作数能否直接读成整数常量
            if (!(op.group(1).equals("add") || op.group(1).equals("sub") || op.group(1).equals("mul") // 检查运算类型和操作数
                    || op.group(1).equals("shl") && distance!=null && distance>=0 && distance<32)) continue; // 跳过本轮剩下的代码，继续下一轮
            String x=op.group(2),y=op.group(3); // 从匹配结果中分别取出左操作数、右操作数
            if ((constant(x)==null && !values.containsKey(x)) || (constant(y)==null && !values.containsKey(y))) continue; // 检查所需名字是否已经登记，有一项不合要求就跳到下一轮
            values.put(line.substring(0,at),ir.emit(out,renameValues(rhs,values))); // 把这次算出的值记到 values，后面用同一名字就能取到
        } // 对 line 的处理结束，继续看下一项
        return all.size()<2 || all.size()>4?null:all; // 把 all 作为当前的结果，条件不符就留空
    } // childArguments 处理完毕

    private List<String> terminalCalls(String header,List<String> lines) { // 处理带指针参数的递归终止调用模式
        Matcher sig=TREE.matcher(header); // 尝试匹配递归函数头
        if (!sig.matches() || lines.size()<9 || lines.size()>34 || !lines.get(0).equals("entry:")) return lines; // 检查递归函数头的格式和操作数，满足条件时保留原指令列表
        Matcher br=COND.matcher(lines.get(2)); // 尝试提取分支条件以及真、假两个去向
        if (!br.matches() || !lines.get(1).startsWith(br.group(1)+" = ")) return lines; // 检查条件跳转的格式和操作数，满足条件时保留原指令列表
        String test=lines.get(1).substring(br.group(1).length()+3); // 跳过等号和空格，只保留右侧的计算内容
        Matcher cmp=COMPARE.matcher(test); // 尝试提取比较方式和左右两个操作数
        if (!cmp.matches()) return lines; // 如果没有匹配到整数比较，就保留原指令列表
        for (int j=2;j<=3;j++) if (constant(cmp.group(j))==null && !cmp.group(j).matches("%arg\\d+")) return lines; // 循环变量 j 从 2 开始，j 不超过 3 时继续
        int yes=lines.indexOf(br.group(2)+":"),no=lines.indexOf(br.group(3)+":"); // 查找条件成立和不成立时分别进入哪一个标签
        int split=Math.max(yes,no); // 取较大值，确定分界位置
        if (Math.min(yes,no)!=3 || yes==no) return lines; // 如果 Math.min(yes,no) 不等于 3 或 yes 等于 no，就保留原指令列表
        List<String> first=lines.subList(4,split),second=lines.subList(split+1,lines.size()); // 按标签边界把两个分支的指令分开
        boolean early=scalar(first); // 检查一段基例代码是否只有合适的标量计算
        boolean leafTrue=early==(yes<no); // 判断 early 等于 yes<no
        List<String> base=early?first:second,body=early?second:first; // 判断哪边直接结束、哪边还会继续调用自己
        if (!scalar(base) || base.size()>6 || body.isEmpty() || !body.get(body.size()-1).startsWith("ret i32 ")) return lines; // 要求终止分支只含标量计算且最多 6 行，主体必须以整数返回结束
        int arity=sig.group(2).split(", ").length; // 记下 sig.group(2).split(", ") 的长度
        Map<String,String> args=new LinkedHashMap<>(); // 建表记录实参对应关系
        for (int j=0;j<arity;j++) args.put("%arg"+j,"%arg"+j); // 循环变量 j 从 0 开始，j 小于 arity 时继续
        List<String> out=new ArrayList<>(lines.subList(0,(early?split:3)+1)); // 把选中的这一段复制出来，单独改写
        List<Map<String,String>> parents=List.of(args); // 按这里的顺序组织成列表
        String allowed=null; // 先用 null 表示 allowed 还没确定
        for (int depth=1;depth<=3;depth++) { // 循环变量 depth 从 1 开始，depth 不超过 3 时继续
            List<Map<String,String>> children=new ArrayList<>(); // 准备存放子项
            List<String> spec=new ArrayList<>(); // 准备存放候选方案
            for (Map<String,String> parent:parents) { // 从 parents 中逐个取出 parent
                List<Map<String,String>> c=childArguments(spec,body,sig.group(1),arity,new LinkedHashMap<>(parent)); // 为每个子调用建立新的形参与实参映射
                if (c==null) return lines; // c 还没确定时，保留原指令列表
                children.addAll(c); // 将 c 一起加入 children
            } // 对 parent 的处理结束，继续看下一项
            if (children.size()>12 || (children.size()*base.size()+parents.size()*body.size())>144) break; // 检查数量和结构限制，满足条件时停止这次查找
            out.addAll(spec); // 将候选方案一起加入 out
            String some=null,all=null; // 分别准备记录部分和全部子调用满足条件的判断
            for (Map<String,String> c:children) { // 从子项中逐个取出 c
                String flag=ir.emit(out,renameValues(test,c)); // 换成这份副本的名字，再生成对应的指令
                if (!leafTrue) flag=ir.emit(out,"xor i1 "+flag+", true"); // 若标记 leafTrue 为假，就判断两个布尔值是否不同
                all=all==null?flag:ir.emit(out,"and i1 "+all+", "+flag); // 根据条件决定是否所有条件都成立才通过
                if (depth<3) some=some==null?flag:ir.emit(out,"or i1 "+some+", "+flag); // 若 depth 小于 3，就根据条件决定是否任一条件成立就通过
            } // 对 c 的处理结束，继续看下一项
            if (allowed!=null) all=ir.emit(out,"and i1 "+allowed+", "+all); // 若 allowed 已经有值，就所有条件都成立才通过
            if (some!=null) { // 这里处理 some 已经有值的情况
                String none=ir.emit(out,"xor i1 "+some+", true"); // 判断两个布尔值是否不同
                allowed=allowed==null?none:ir.emit(out,"and i1 "+allowed+", "+none); // 根据条件决定是否所有条件都成立才通过
            } // 这个分支到这里结束
            String take="p6term"+ir.fresh().substring(1),next="p6full"+ir.fresh().substring(1); // 为可以直接处理的终点和需要完整调用的路径命名
            out.add("br i1 "+all+", label %"+take+", label %"+next); // 按条件把控制流接到真、假两个目标
            out.add(take+":"); // 写入基本块标签，后面的指令从这里开始
            String value=inlineTree(out,body,base,br.group(1),leafTrue,depth,new LinkedHashMap<>(args),null,null); // 递归复制有限深度的调用树并替换参数
            out.add("ret i32 "+value); // 让生成的函数返回结果
            out.add(next+":"); // 写入基本块标签，后面的指令从这里开始
            parents=children; // 把 children 作为当前的 parents
        } // 本轮处理完，更新 depth 再检查循环条件
        out.addAll(lines.subList((early?split:3)+1,lines.size())); // 将选中的内容一起加入 out
        return out; // 把 terminalCalls 得到的结果交回调用者
    } // terminalCalls 处理完毕

    List<String> expand(String header,List<String> lines) { // 识别基例与递归分支，选择可行的展开路径
        if (header.contains("ptr ")) return terminalCalls(header,lines); // 如果 header 中有 “ptr”，就提前返回
        Matcher sig=SIG.matcher(header); // 尝试匹配函数签名
        if (!sig.matches() || lines.size()<9 || lines.size()>35 || !lines.get(0).equals("entry:")) return lines; // 检查函数签名的格式和操作数，满足条件时保留原指令列表
        Matcher branch=COND.matcher(lines.get(2)); // 尝试提取分支条件以及真、假两个去向
        if (!branch.matches() || !lines.get(1).startsWith(branch.group(1)+" = ")) return lines; // 检查条件跳转的格式和操作数，满足条件时保留原指令列表
        String test=lines.get(1).substring(lines.get(1).indexOf(" = ")+3); // 跳过等号和空格，只保留右侧的计算内容
        Matcher cmp=COMPARE.matcher(test); // 尝试提取比较方式和左右两个操作数
        if (!cmp.matches() || !cmp.group(2).matches("%arg\\d+") || constant(cmp.group(3))==null) return lines; // 如果没有匹配到整数比较或 cmp.group(2) 不符合给定格式或解析出的整数还没确定时，保留原指令列表
        int coordinate=Integer.parseInt(cmp.group(2).substring(4)); // 把十进制文本读成整数
        int yes=lines.indexOf(branch.group(2)+":"), no=lines.indexOf(branch.group(3)+":"); // 找到真分支和假分支在函数体中的位置
        if (Math.min(yes,no)!=3 || yes==no) return lines; // 如果 Math.min(yes,no) 不等于 3 或 yes 等于 no，就保留原指令列表
        int divide=Math.max(yes,no); // 取较大值，结果记作 divide
        List<String> first=lines.subList(4,divide), second=lines.subList(divide+1,lines.size()); // 把两条路径的代码分别取出来
        boolean firstLeaf=scalar(first); // 检查一段基例代码是否只有合适的标量计算
        List<String> base=firstLeaf?first:second, body=firstLeaf?second:first; // 根据哪个分支是递归终点，分清基础情况和递归体
        if (!scalar(base) || base.size()>9 || body.isEmpty() || !body.get(body.size()-1).startsWith("ret i32 ")) return lines; // 这里只展开较短的标量终止分支，主体末尾也必须返回整数
        boolean leafTrue=firstLeaf==(yes<no); // 判断 firstLeaf 等于 yes<no
        int arity=sig.group(2).split(", ").length, calls=0, from=-1; // 统计形参数，准备记录自调用次数和出现位置
        String common=null; // 先用 null 表示 common 还没确定
        for (int i=0;i<body.size()-1;i++) { // 循环变量 i 从 0 开始，i 小于 body.size()-1 时继续
            String line=body.get(i); // 取出循环体中下标为 i 的那一行
            if (line.endsWith(":") || line.contains("phi ") || line.contains("alloca ") || line.startsWith("br ")) return lines; // 检查是否涉及额外的内存分配，满足条件时保留原指令列表
            Matcher call=CALL.matcher(line); // 尝试匹配函数调用
            if (!call.matches()) continue; // 如果没有匹配到函数调用，就跳过这一项
            if (!call.group(2).equals(sig.group(1))) return lines; // 调用名与当前函数名不一致，说明这里不是直接递归
            String[] args=call.group(3).split(", "); // 把参数列表拆成单个参数
            if (args.length!=arity || !args[coordinate].startsWith("i32 ")) return lines; // 检查长度和下标是否合法，满足条件时保留原指令列表
            String arg=args[coordinate].substring(4); // 从当前文本截出实参
            if (arg.equals("undef") || common!=null && !common.equals(arg)) return lines; // 检查所需信息是否齐全，满足条件时保留原指令列表
            if (from<0) from=i; // 若 from 小于 0，就把 i 作为当前的 from
            common=arg; // 把 arg 作为当前的 common
            calls++; // 把 calls 加一
        } // 本轮处理完，更新 i 再检查循环条件
        if (calls<2 || calls>4) return lines; // 如果 calls 小于 2 或 calls 大于 4，就保留原指令列表

        List<String> expanded=levels(lines,body,base,branch.group(1),test,cmp.group(2),leafTrue, // 推导递归步进，构造分层展开的代码
                (firstLeaf?divide:3)+1,arity,common,calls); // 用起始位置、参数个数和分支数估算能展开几层
        if (expanded!=null) return expanded; // 如果 expanded 已经有值，就返回 expanded
        int split=(firstLeaf?divide:3)+1+from; // 根据前面的值计算分界位置
        List<String> result=new ArrayList<>(lines.subList(0,split)); // 把选中的这一段复制出来，单独改写
        String check=ir.emit(result,renameValues(test,Map.of(cmp.group(2),common))); // 换成这份副本的名字，再生成对应的指令
        String leaves="p6leaf"+ir.fresh().substring(1), deeper="p6deep"+ir.fresh().substring(1); // 分别为浅层展开和继续递归的路径取新标签
        result.add("br i1 "+check+", label %"+(leafTrue?leaves:deeper)+", label %"+(leafTrue?deeper:leaves)); // 按条件把控制流接到真、假两个目标
        result.add(leaves+":"); // 写入基本块标签，后面的指令从这里开始
        Map<String,String> local=new HashMap<>(); // 用 local 按名字快速查找对应值
        for (String text:body.subList(from,body.size())) { // 沿给定顺序依次检查 text 对应的内容
            String line=renameValues(text,local); // 按新旧名字对照表改写这一行的寄存器引用
            Matcher call=CALL.matcher(line); // 尝试匹配函数调用
            if (!call.matches()) { // 这里处理没有匹配到函数调用的情况
                int at=text.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
                if (at<0) result.add(line); // 若这行没有定义新值，就把这条指令原样加入新列表
                else local.put(text.substring(0,at),ir.emit(result,line.substring(line.indexOf(" = ")+3))); // 把这次算出的值记到 local，后面用同一名字就能取到
                continue; // 跳过本轮剩下的代码，继续下一轮
            } // 这个分支到这里结束
            String[] args=call.group(3).split(", "); // 把参数列表拆成单个参数
            Map<String,String> names=new HashMap<>(); // 建表记录原名和新值的对应关系
            names.put(branch.group(1),Boolean.toString(leafTrue)); // 记住原名字对应的新值，改写后续引用时直接查表
            for (int i=0;i<arity;i++) names.put("%arg"+i,args[i].substring(4)); // 循环变量 i 从 0 开始，i 小于 arity 时继续
            for (String s:base) { // 从基址中逐个取出 s
                if (s.startsWith("ret i32 ")) local.put(call.group(1),renameValues(s.substring(8),names)); // 如果这条指令是整数返回，就把这次算出的值记到 local，后面用同一名字就能取到
                else { // 这里处理不需要展开成子调用的普通指令
                    int at=s.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
                    names.put(s.substring(0,at),ir.emit(result,renameValues(s.substring(at+3),names))); // 记住原名字对应的新值，改写后续引用时直接查表
                } // 这个分支到这里结束
            } // 对 s 的处理结束，继续看下一项
        } // 对 text 的处理结束，继续看下一项
        result.add(deeper+":"); // 写入基本块标签，后面的指令从这里开始
        result.addAll(lines.subList(split,lines.size())); // 将选中的内容一起加入 result
        return result; // 把 expand 得到的结果交回调用者
    } // expand 处理完毕
} // LeafCalls 的定义到这里结束


final class RecursionCache { // 给合适的递归树和重复循环加入结果缓存
    private static final Pattern SIGNATURE=Pattern.compile("define i32 @(\\w+)\\((i32 %arg\\d+(?:, i32 %arg\\d+){0,2})\\) \\{"); // 定义正则，后面用来识别函数头
    private static final int SIZE=8192; // 把 SIZE 设为 8192
    private int count; // 为生成的缓存定义和辅助函数提供互不重复的编号
    private final StringBuilder tables=new StringBuilder(); // 准备拼接要输出的文本

    private boolean eligible(List<String> lines,String name,int arity) { // 核对函数体形状、自调用和副作用条件
        if (lines.size()>80 || !lines.get(0).equals("entry:")) return false; // 如果指令的数量大于 80 或 lines[0] 与 “entry:” 不同，就返回假
        Map<String,Integer> origin=new HashMap<>(); // 建表记录值的原始来源
        Set<String> bounded=new HashSet<>(); // 用集合记录已有范围的值
        for (int i=0;i<arity;i++) origin.put("%arg"+i,i); // 循环变量 i 从 0 开始，i 小于 arity 时继续
        int calls=0,most=0; // 从零开始统计调用次数和用到的最大记录
        for (String s:lines) { // 逐行扫描这段指令
            if (s.endsWith(":")) {calls=0;continue;} // s 以“:”结尾时，把 calls 改为 0，跳到下一轮
            if (s.contains("alloca ") || s.contains("load ") || s.contains("store ") // 检查是否涉及额外的内存分配
                    || s.contains("undef") || s.contains("poison") || s.contains("freeze ")) return false; // 返回假，表示这个条件不成立
            int eq=s.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            if (eq<0) { // 这里处理这行没有定义新值的情况
                if (!s.startsWith("br ") && !s.startsWith("ret i32 ")) return false; // 如果这条指令不是跳转且这条指令不是整数返回，就返回假
                continue; // 跳过本轮剩下的代码，继续下一轮
            } // 这个分支到这里结束
            String rhs=s.substring(eq+3); // 跳过等号和空格，只保留右侧的计算内容
            if (rhs.startsWith("call ")) { // 这里处理这条指令是调用的情况
                String prefix="call i32 @"+name+"("; // 把各部分拼成前缀状态
                if (!rhs.startsWith(prefix)) return false; // 如果 rhs 不以 prefix 开头，就返回假
                String[] args=rhs.substring(prefix.length(),rhs.length()-1).split(", "); // 把参数列表拆成单个参数
                if (args.length!=arity) return false; // 如果 args.length 不等于 arity，就返回假
                for (int i=0;i<arity;i++) { // 循环变量 i 从 0 开始，i 小于 arity 时继续
                    if (!args[i].startsWith("i32 ")) return false; // 如果 args[i] 不以“i32”开头，就返回假
                    String value=args[i].substring(4); // 从 args[i] 截出当前值
                    if (IR.constant(value)==null && !bounded.contains(value) // 检查边界是否足够明确
                            && origin.getOrDefault(value,-1)!=i) return false; // 返回假，表示这个条件不成立
                } // 本轮处理完，更新 i 再检查循环条件
                most=Math.max(most,++calls); // 取较大值，结果记作 most
            } else { // 对剩下的运算继续追查它来自哪个参数
                Matcher op=IR.BINARY.matcher(rhs); // 用 IR.BINARY 匹配 rhs
                if (!op.matches()) continue; // 如果没有匹配到模式 op，就跳过这一项
                Integer arg=origin.get(op.group(2)), k=IR.constant(op.group(3)); // 查左操作数的原始参数编号，尝试把右操作数解析成常量
                if (op.group(1).equals("srem") && k!=null && k>0 && k<=256) bounded.add(s.substring(0,eq)); // 检查运算类型和操作数
                if (arg==null || k==null) continue; // 如果 arg 还没确定或 k 还没确定时，跳过这一项
                if (((op.group(1).equals("add") || op.group(1).equals("sub")) && Math.abs((long)k)<=32) // 检查运算类型和操作数
                        || (op.group(1).equals("srem") && k>0 && k<=SIZE)) // 也要检查操作是 srem、k 大于 0、k 不超过 SIZE
                    origin.put(s.substring(0,eq),arg); // 记下值的原始来源
            } // 这个分支到这里结束
        } // 对 s 的处理结束，继续看下一项
        return most>=2; // 判断 most 至少为 2
    } // eligible 处理完毕

    boolean reusableTree(String header,List<String> original) { // 判断当前递归树是否符合缓存条件与预算
        Matcher m=SIGNATURE.matcher(header); // 尝试匹配函数头
        return count<4 && m.matches() && eligible(original,m.group(1),m.group(2).split(", ").length); // 检查函数头的格式和操作数
    } // reusableTree 处理完毕

    String instrument(String header,List<String> original,String optimized) { // 命中缓存才省掉重复的递归计算。没有命中时仍需计算并保存结果
        Matcher m=SIGNATURE.matcher(header); // 尝试匹配函数头
        if (count>=4 || !m.matches()) return optimized; // 如果 count 至少为 4 或没有匹配到函数头，就返回 optimized
        int n=m.group(2).split(", ").length; // 记下 m.group(2).split(", ") 的长度
        if (!eligible(original,m.group(1),n)) { // 这里处理 eligible 的检查未通过的情况
            String cached=cacheLoop(optimized,false); // 为符合限制的模运算循环生成复用路径
            if (!cached.equals(optimized) || n!=2 || !optimized.contains(" = srem i32 ")) return cached; // 检查是否包含需要检查的内容
            String before=String.join("\n",original); // 把优化前的函数体拼回文本，后面判断能否缓存这个循环
            String paired=cacheLoop(before,true); // 为符合限制的模运算循环生成复用路径
            return paired.equals(before)?optimized:paired; // paired 与 before 相同时取 optimized，否则取 paired
        } // 上面的情况会直接返回，其余情况继续往下判断
        List<String> keys=new ArrayList<>(), out=new ArrayList<>(); // 分别记录查询时要核对的键、新生成的指令
        for (int i=0;i<n;i++) keys.add("%arg"+i); // 循环变量 i 从 0 开始，i 小于 n 时继续
        out.add("p6lookup:"); // 按 IR 格式写出这一行内容
        lookup(out,keys,"entry",-1); // 生成索引、实参核验和命中时的返回逻辑
        for (String s:optimized.split("\n")) { // 把文本拆开，再逐项取出 s
            if (s.startsWith("  ret i32 ")) remember(out,keys,s.substring(10)); // 如果这条指令是整数返回，就将实参及计算结果写入缓存条目
            out.add(s); // 把这条指令原样加入新列表
        } // 对 s 的处理结束，继续看下一项
        return String.join("\n",out)+"\n"; // 将加入查询和写回逻辑的函数体按行拼好
    } // instrument 处理完毕

    private void lookup(List<String> out,List<String> keys,String miss,int remainder) { // 生成索引、实参核验和命中时的返回逻辑
        int n=keys.size(); // 统计查询时要核对的键的数量
        String global="@p6.memo."+count++; // 把各部分拼成 global 所需的文本
        int capacity=remainder>=0?32768:SIZE; // remainder 至少为 0 时取 32768，否则取 SIZE
        String type="["+capacity+" x ["+(n+2)+" x i32]]"; // 把各部分拼成类型
        tables.append(global+" = internal global "+type+" zeroinitializer, align 16\n"); // 把这一段文本接到已有输出后面
        String hash=keys.get(0); // 用 0 在查询时要核对的键里查找对应项
        if (remainder>=0) { // 这里处理 remainder 至少为 0 的情况
            String d=keys.get(1-remainder); // 从查询时要核对的键里取出下标 1-remainder 处的内容
            out.add("  %cache.lower = sub i32 "+d+", 1"); // 计算 d 减 1
            out.add("  %cache.twice = mul i32 %cache.lower, "+d); // 把两项相乘
            out.add("  %cache.offset = lshr i32 %cache.twice, 1"); // 逻辑右移，高位补零
            out.add("  %cache.hash = add i32 %cache.offset, "+keys.get(remainder)); // 把两项加起来
            hash="%cache.hash"; // 把 hash 设为 “%cache.hash”
        } else for (int i=1;i<n;i++) { // 循环变量 i 从 1 开始，i 小于 n 时继续
            out.add("  %cache.mul"+i+" = mul i32 "+hash+", 131"); // 计算 hash 乘 131
            hash="%cache.hash"+i; // 把各部分拼成 hash 所需的文本
            out.add("  "+hash+" = add i32 %cache.mul"+i+", "+keys.get(i)); // 把两项加起来
        } // 本轮处理完，更新 i 再检查循环条件
        out.add("  %cache.slot = and i32 "+hash+", "+(capacity-1)); // 按位与留下两边共同为 1 的位
        out.add("  %cache.p0 = getelementptr "+type+", ptr "+global+", i32 0, i32 %cache.slot, i32 0"); // 按元素类型和下标算地址，暂时不读写内存
        if (n==2) { // 这里处理 n 等于 2 的情况
            out.add("  %cache.lo = zext i32 "+keys.get(0)+" to i64"); // 高位补零，将值扩到更宽的类型
            out.add("  %cache.hi = zext i32 "+keys.get(1)+" to i64"); // 高位补零，将值扩到更宽的类型
            out.add("  %cache.top = shl i64 %cache.hi, 32"); // 左移，相当于乘以对应的 2 的幂
            out.add("  %cache.key = or i64 %cache.top, %cache.lo"); // 用按位或合并位标记
            out.add("  %cache.p2 = getelementptr i32, ptr %cache.p0, i64 2"); // 按元素类型和下标算地址，暂时不读写内存
            out.add("  %cache.prior = load i64, ptr %cache.p0, align 8"); // 从算好的地址读出保存的值
            out.add("  %cache.data = load i64, ptr %cache.p2, align 8"); // 从算好的地址读出保存的值
            out.add("  %cache.ok0 = icmp eq i64 %cache.key, %cache.prior"); // 检查两边是否相等
            out.add("  %cache.ok1 = icmp ne i64 %cache.data, 0"); // 检查两边是否不同
            out.add("  %cache.ok2 = and i1 %cache.ok0, %cache.ok1"); // 按位与留下两边共同为 1 的位
            out.add("  br i1 %cache.ok2, label %p6hit, label %"+miss); // 按条件把控制流接到真、假两个目标
            out.add("p6hit:"); // 按 IR 格式写出这一行内容
            out.add("  %cache.value = trunc i64 %cache.data to i32"); // 截去高位，只保留目标类型容得下的低位
            out.add("  ret i32 %cache.value"); // 按 IR 格式写出这一行内容
            return; // 提前结束当前方法
        } // 上面的情况会直接返回，其余情况继续往下判断
        for (int i=1;i<n+2;i++) // 循环变量 i 从 1 开始，i 小于 n+2 时继续
            out.add("  %cache.p"+i+" = getelementptr i32, ptr %cache.p0, i64 "+i); // 按元素类型和下标算地址，暂时不读写内存
        out.add("  %cache.tag = load i32, ptr %cache.p"+n); // 从算好的地址读出保存的值
        out.add("  %cache.ok0 = icmp eq i32 %cache.tag, 1"); // 检查两边是否相等
        for (int i=0;i<n;i++) { // 循环变量 i 从 0 开始，i 小于 n 时继续
            out.add("  %cache.k"+i+" = load i32, ptr %cache.p"+i); // 从算好的地址读出保存的值
            out.add("  %cache.eq"+i+" = icmp eq i32 %cache.k"+i+", "+keys.get(i)); // 检查两边是否相等
            out.add("  %cache.ok"+(i+1)+" = and i1 %cache.ok"+i+", %cache.eq"+i); // 按位与留下两边共同为 1 的位
        } // 本轮处理完，更新 i 再检查循环条件
        out.add("  br i1 %cache.ok"+n+", label %p6hit, label %"+miss); // 按条件把控制流接到真、假两个目标
        out.add("p6hit:"); // 按 IR 格式写出这一行内容
        out.add("  %cache.value = load i32, ptr %cache.p"+(n+1)); // 从算好的地址读出保存的值
        out.add("  ret i32 %cache.value"); // 按 IR 格式写出这一行内容
    } // lookup 处理完毕

    private void remember(List<String> out,List<String> keys,String answer) { // 将实参及计算结果写入缓存条目
        int n=keys.size(); // 统计查询时要核对的键的数量
        if (n==2) { // 这里处理 n 等于 2 的情况
            out.add("  store i64 %cache.key, ptr %cache.p0, align 8"); // 把这次更新的结果写回目标地址
            String name="%cache.saved"+out.size(); // 把各部分拼成结果名
            out.add("  "+name+" = zext i32 "+answer+" to i64"); // 高位补零，把 answer 从 i32 转为 i64
            out.add("  "+name+".valid = or i64 "+name+", 4294967296"); // 用按位或合并位标记
            out.add("  store i64 "+name+".valid, ptr %cache.p2, align 8"); // 把这次更新的结果写回目标地址
            return; // 提前结束当前方法
        } // 上面的情况会直接返回，其余情况继续往下判断
        for (int i=0;i<n;i++) out.add("  store i32 "+keys.get(i)+", ptr %cache.p"+i); // 循环变量 i 从 0 开始，i 小于 n 时继续
        out.add("  store i32 "+answer+", ptr %cache.p"+(n+1)); // 把这次更新的结果写回目标地址
        out.add("  store i32 1, ptr %cache.p"+n); // 把这次更新的结果写回目标地址
    } // remember 处理完毕

    boolean outline(Map<String,BasicBlock> blocks,BasicBlock head) { // 尝试提取符合条件的循环以便复用
        int n=head.lines.size()-2; // 用循环头的指令数减去 2
        if (count>=4 || blocks.size()<=4 || n<1 || n>3 || head.predecessors.size()!=2) return false; // 检查块的前驱和跳转关系，有一项不合要求就返回假
        Matcher branch=COND.matcher(terminator(head)); // 尝试提取分支条件以及真、假两个去向
        if (!branch.matches() || branch.group(2).equals(branch.group(3))) return false; // 如果没有匹配到条件跳转或真分支标签与假分支标签相同，就返回假
        BasicBlock body=blocks.get(branch.group(2)); // 找到条件成立时会进入的块
        if (body==head || body.predecessors.size()!=1 || !head.predecessors.contains(body) // 检查块的前驱和跳转关系
                || body.lines.size()>6 || !terminator(body).equals("br label %"+head.name) // 也要检查循环体的指令数大于 6
                || body.lines.stream().noneMatch(s->s.contains(" = srem i32 "))) return false; // 未满足 outline 的要求，交回调用者处理
        BasicBlock pre=head.predecessors.get(head.predecessors.get(0)==body?1:0); // 取出对应的前驱，检查从哪里进入当前块
        if (pre==head || pre.name.equals("entry") || !terminator(pre).equals("br label %"+head.name)) return false; // 检查块末跳转是否符合预期，有一项不合要求就返回假
        Set<String> states=new LinkedHashSet<>(), defs=new HashSet<>(); // 分别记录需要跨轮传递的状态、每个名字对应的定义
        List<String> signature=new ArrayList<>(), args=new ArrayList<>(); // 分别记录函数签名的各部分、实参对应关系
        List<String> code=new ArrayList<>(List.of("entry:","  br label %"+head.name,head.name+":")); // 拷贝当前内容，准备单独处理 code
        for (int i=0;i<n;i++) { // 循环变量 i 从 0 开始，i 小于 n 时继续
            String phi=head.lines.get(i); // 取出循环头的指令中下标为 i 的那一行
            if (!phi.contains(" = phi i32 ")) return false; // 如果 phi 中没有 “= phi i32”，就返回假
            String key=phi.split(" = ")[0], seed=edgeValue(phi,pre.name), feedback=edgeValue(phi,body.name); // 从 phi 拆出状态名、第一次进入的初值和回边更新值
            if (seed==null || feedback==null || seed.equals("undef")) return false; // 如果 seed 还没确定或 feedback 还没确定或 seed 与 “undef” 相同，就返回假
            states.add(key); // 把 key 加入 states
            signature.add("i32 %arg"+i); // 收集函数签名的各部分，留给后面统一处理
            args.add("i32 "+seed); // 收集实参对应关系，留给后面统一处理
            code.add("  "+key+" = phi i32 [ %arg"+i+", %entry ], [ "+feedback+", %"+body.name+" ]"); // 为每条来边列出对应的值，运行时只取其中一个
        } // 本轮处理完，更新 i 再检查循环条件
        defs.addAll(states); // 将需要跨轮传递的状态一起加入 defs
        defs.add(branch.group(1)); // 把分支条件加入 defs
        code.add("  "+head.lines.get(n)); // 按 IR 格式写出这一行内容
        code.add("  br i1 "+branch.group(1)+", label %"+body.name+", label %p6done"); // 按条件把控制流接到真、假两个目标
        code.add(body.name+":"); // 写入基本块标签，后面的指令从这里开始
        for (String line:body.lines) { // 逐行检查循环体的指令
            if (line.contains(" = ")) defs.add(line.split(" = ")[0]); // 若 line 中有等号，就把结果名和改写后的表达式拼成一条指令
            code.add("  "+line); // 按 IR 格式写出这一行内容
        } // 对 line 的处理结束，继续看下一项
        String output=null; // 先用 null 表示 output 还没确定
        Pattern registers=Pattern.compile("%[A-Za-z_.$][A-Za-z0-9_.$]*"); // 定义正则，后面用来识别寄存器名
        for (BasicBlock other:blocks.values()) { // 还要检查循环以外的块有没有引用这些状态
            if (other==head || other==body) continue; // 如果 other 等于 head 或 other 等于 body，就跳过这一项
            for (String line:other.lines) { // 逐行检查 other 的指令
                Matcher uses=registers.matcher(line); // 准备找出这段文字里所有以 % 开头的名字
                while (uses.find()) if (defs.contains(uses.group())) { // 在这条指令里继续查找寄存器名
                    if (!states.contains(uses.group()) || output!=null && !output.equals(uses.group())) return false; // 检查结果是否还有其他用途，有一项不合要求就返回假
                    output=uses.group(); // 从匹配结果中取出 uses 匹配的内容
                } // 这个分支到这里结束
            } // 对 line 的处理结束，继续看下一项
        } // 对 other 的处理结束，继续看下一项
        if (output==null) return false; // output 还没确定时，返回假
        code.add("p6done:"); // 按 IR 格式写出这一行内容
        code.add("  ret i32 "+output); // 按 IR 格式写出这一行内容
        String original=String.join("\n",code)+"\n", symbol="@p6.loop."+count; // 保存原始代码，并给提取出来的循环分配独立函数名
        String transformed=cacheLoop(original,false); // 为符合限制的模运算循环生成复用路径
        if (transformed.equals(original)) return false; // 如果 transformed 与 original 相同，就返回假
        tables.append("define internal i32 ").append(symbol).append("(") // 把这一段文本接到已有输出后面
                .append(String.join(", ",signature)).append(") {\n").append(transformed).append("}\n"); // 拼入参数列表和改写后的函数体
        head.lines=new ArrayList<>(List.of(output+" = call i32 "+symbol+"("+String.join(", ",args)+")", // 把整理后的指令写回 head 块
                "br label %"+branch.group(3))); // 无条件跳到 branch.group 块
        blocks.remove(body.name); // 从块表移除已被替代的循环体的标签
        return true; // 告诉调用者这次尝试成功了
    } // outline 处理完毕

    private boolean translated(String value,String origin,BasicBlock body) { // 检查变量是否为原值或相差一个小常量
        if (value.equals(origin)) return true; // 如果 value 与 origin 相同，就返回真
        for (String line:body.lines) if (line.startsWith(value+" = ")) { // 逐行检查循环体的指令
            Matcher op=BINARY.matcher(line.substring(value.length()+3)); // 按整数二元运算的格式匹配，提取运算符和左右两项
            if (!op.matches() || !op.group(2).equals(origin)) return false; // 如果没有匹配到整数二元运算或左操作数与 origin 不同，就返回假
            Integer k=constant(op.group(3)); // 检查右操作数能否直接读成整数常量
            return k!=null && Math.abs((long)k)<=32 && (op.group(1).equals("add") || op.group(1).equals("sub")); // 检查运算类型和操作数
        } // 上面的情况会直接返回，其余情况继续往下判断
        return false; // 返回假，表示这个条件不成立
    } // translated 处理完毕

    private String cacheLoop(String original,boolean requirePair) { // 为符合限制的模运算循环生成复用路径
        if (!original.contains(" = srem i32 ") || original.contains("undef") || original.length()>1600) return original; // 检查是否包含需要检查的内容
        Map<String,BasicBlock> blocks=new LinkedHashMap<>(); // 建表记录标签对应的基本块
        BasicBlock current=null; // 暂时还没有找到当前值
        for (String s:original.split("\n")) { // 把文本拆开，再逐项取出 s
            if (s.endsWith(":")) { // 这里处理 s 以“:”结尾的情况
                current=new BasicBlock(s.substring(0,s.length()-1)); // 新建保存 current 路径指令的基本块
                blocks.put(current.name,current); // 把 current 按标签加入块表
            } else current.lines.add(s.trim()); // 向 current 块追加 s.trim()
        } // 对 s 的处理结束，继续看下一项
        BasicBlock entry=blocks.get("entry"); // 找到入口块，查看函数开始时的指令
        if (blocks.size()!=4 || entry.lines.size()!=1 || !terminator(entry).startsWith("br label %")) return original; // 如果基本块的数量不等于 4 或入口块的指令数不等于 1 条或这条指令不是无条件跳转，就沿用原内容
        BasicBlock header=blocks.get(terminator(entry).substring(10)); // 找到入口块，查看函数开始时的指令
        int arity=header.lines.size()-2; // 用头部的指令数减去 2，算出参数个数
        if (arity<1 || arity>3) return original; // 如果 arity 小于 1 或 arity 大于 3，就沿用原内容
        Matcher branch=COND.matcher(terminator(header)); // 尝试提取分支条件以及真、假两个去向
        if (!branch.matches()) return original; // 如果没有匹配到条件跳转，就沿用原内容
        BasicBlock body=blocks.get(branch.group(2)), done=blocks.get(branch.group(3)); // 根据条件跳转分清循环体与退出块
        if (body==header || !terminator(body).equals("br label %"+header.name) || body.lines.size()>6 // 检查块中指令数量和结构
                || done.lines.size()!=1 || !terminator(done).startsWith("ret i32 ")) return original; // 返回原来的内容
        List<String> states=new ArrayList<>(), updates=new ArrayList<>(); // 分别记录需要跨轮传递的状态、更新方式
        Map<String,String> names=new HashMap<>(); // 建表记录原名和新值的对应关系
        for (String line:header.lines.subList(0,arity)) { // 逐行检查这一段指令
            if (!line.contains(" = phi i32 ")) return original; // 如果 line 中没有 “= phi i32”，就沿用原内容
            String state=line.split(" = ")[0], init=edgeValue(line,"entry"), update=edgeValue(line,body.name); // 读出一项循环状态和它在入口、回边上的值
            if (init==null || update==null) return original; // 如果 init 还没确定或 update 还没确定时，沿用原内容
            states.add(state); // 把 state 加入 states
            names.put(state,init); // 登记替换关系，后面用 init 代替 state
            updates.add(update); // 把 update 加入 updates
        } // 对 line 的处理结束，继续看下一项
        String result=terminator(done).substring(8); // 截出后面要使用的操作数
        String condition=header.lines.get(arity); // 取出头部的指令中下标为 arity 的那一行
        if (!states.contains(result) || !condition.startsWith(branch.group(1)+" = ")) return original; // 检查是否包含需要检查的内容
        String test=condition.substring(condition.indexOf(" = ")+3); // 跳过等号和空格，只保留右侧的计算内容
        Matcher cmp=COMPARE.matcher(test); // 尝试提取比较方式和左右两个操作数
        if (!cmp.matches() || !states.contains(cmp.group(2)) || constant(cmp.group(3))==null) return original; // 如果没有匹配到整数比较或 states 中没有左操作数或解析出的整数还没确定时，沿用原内容
        List<String> out=new ArrayList<>(List.of("entry:","  %cache.test = "+renameValues(test,names), // 拷贝当前内容，准备单独处理 out
                "  br i1 %cache.test, label %p6lookup, label %p6base", // 满足循环条件才查缓存，否则直接走基础返回路径
                "p6base:","  ret i32 "+names.get(result),"p6lookup:")); // 无需进入循环时就返回初值，后面才是查表代码
        boolean reduction=false; // 把 reduction 标为假
        String residual=null, divisor=null, dividend=null; // 准备分别记录余数、除数和被除数
        int id=0; // 把编号设为 0
        for (String line:body.lines.subList(0,body.lines.size()-1)) { // 逐行检查计算部分，最后一条跳转单独处理
            int at=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            if (at<0) return original; // 如果这行没有定义新值，就沿用原内容
            String rhs=line.substring(at+3); // 跳过等号和空格，只保留右侧的计算内容
            Matcher m=BINARY.matcher(rhs); // 按整数二元运算的格式匹配，提取运算符和左右两项
            if (!m.matches()) return original; // 如果没有匹配到整数二元运算，就沿用原内容
            for (String v:List.of(m.group(2),m.group(3))) if (constant(v)==null && !names.containsKey(v)) return original; // 逐个处理这几个候选项
            if (m.group(1).equals("srem") && states.contains(m.group(3))) { // 这里处理操作是 srem 且 states 中有右操作数的情况
                reduction=true; // 把 reduction 标为真
                residual=line.substring(0,at); // 取等号左侧定义的结果名
                divisor=m.group(3); // 从匹配结果中取出右操作数
                dividend=m.group(2); // 从匹配结果中取出左操作数
            } // 这个分支到这里结束
            String dest="%cache.next"+id++; // 把各部分拼成目标
            out.add("  "+dest+" = "+renameValues(rhs,names)); // 复制这条指令，同时换成当前路径的新名字
            names.put(line.substring(0,at),dest); // 记住原名字对应的新值，改写后续引用时直接查表
        } // 对 line 的处理结束，继续看下一项
        if (!reduction) return original; // 如果标记 reduction 为假，就沿用原内容
        List<String> keys=new ArrayList<>(); // 准备存放查询时要核对的键
        for (String update:updates) { // 从更新方式中逐个取出 update
            if (!names.containsKey(update)) return original; // 如果 names 中没有 update，就沿用原内容
            keys.add(names.get(update)); // 把 update 替换后的名字加入 keys
        } // 对 update 的处理结束，继续看下一项
        int rem=states.indexOf(divisor); // 查找 divisor 首次出现的位置
        if (arity!=2 || rem<0 || !translated(updates.get(rem),residual,body) // 检查除数及取值范围
                || !translated(updates.get(1-rem),divisor,body)) rem=-1; // 把 rem 设为 -1
        String a=rem<0?null:names.get(states.get(1-rem)), b=names.get(divisor); // 找到另一个状态和除数在新函数中对应的名字
        boolean contract=rem>=0 && translated(dividend,states.get(1-rem),body) && cmp.group(2).equals(divisor) // 检查被除数能否从另一个循环状态推出来
                && (cmp.group(1).equals("ne") || cmp.group(1).equals("sgt")) && cmp.group(3).equals("0") // 只有支持的非零或正数测试才继续这个特殊处理
                && a!=null && b!=null && a.startsWith("%") && b.startsWith("%") && !a.equals(b); // 还要求两个操作数都已找到，且是合适的寄存器名
        if (requirePair && !contract) return original; // 如果标记 requirePair 为真且标记 contract 为假，就沿用原内容
        if (contract) { // 这里处理标记 contract 为真的情况
            Map<String,String> joint=Map.of(a,"%join.a",b,"%join.b"); // 建立这次改写用的对照表
            out.replaceAll(line->renameValues(line,joint)); // 按新的替换关系逐项改写 out
            keys.replaceAll(k->joint.getOrDefault(k,k)); // 按新的替换关系逐项改写 keys
        } // 对 contract 成立时的处理到这里结束
        String credit="@p6.credit."+count; // 把各部分拼成 credit 所需的文本
        tables.append(credit+" = internal global i32 2048\n"); // 把这一段文本接到已有输出后面
        out.addAll(1,List.of("  %cache.credit = load i32, ptr "+credit, // 将 1 一起加入 out
                "  %cache.enabled = icmp ne i32 %cache.credit, 0", // 查看继续使用缓存的预算有没有耗尽
                "  br i1 %cache.enabled, label %p6warm, label %p6cold","p6warm:")); // 有预算才查表，否则直接执行原来的循环
        if (contract) out.addAll(5,List.of( // 标记 contract 为真时，将 5 一起加入 out
                "  %join.a = phi i32 [ "+a+", %entry ], [ %prior.a, %p6cold ]", // 为每条来边列出对应的值，运行时只取其中一个
                "  %join.b = phi i32 [ "+b+", %entry ], [ %prior.b, %p6cold ]")); // 为每条来边列出对应的值，运行时只取其中一个
        lookup(out,keys,header.name,rem); // 生成索引、实参核验和命中时的返回逻辑
        if (!contract) out.addAll(out.size()-1,List.of("  %cache.more = add i32 %cache.credit, 7", // 标记 contract 为假时，将 out.size()-1 一起加入 out
                "  %cache.cap = icmp ult i32 %cache.more, 2048", // 检查增加后的缓存预算是否小于 2048
                "  %cache.reward = select i1 %cache.cap, i32 %cache.more, i32 2048", // 最多保留 2048 的预算，避免它无限增长
                "  store i32 %cache.reward, ptr "+credit)); // 把新的预算写回，以便下次调用时使用
        out.add(header.name+":"); // 写入基本块标签，后面的指令从这里开始
        for (int i=0;i<arity;i++) out.add("  "+states.get(i)+" = phi i32 [ "+keys.get(i)+", %p6lookup ], [ " // 循环变量 i 从 0 开始，i 小于 arity 时继续
                +updates.get(i)+", %"+body.name+" ]"); // 给每个状态的 phi 补上从循环体跳回来的新值
        out.add("  "+condition); // 按 IR 格式写出这一行内容
        out.add("  "+terminator(header)); // 按 IR 格式写出这一行内容
        out.add(body.name+":"); // 写入基本块标签，后面的指令从这里开始
        for (String line:body.lines) out.add("  "+line); // 逐行检查循环体的指令，按 IR 格式写出这一行内容
        out.add(done.name+":"); // 写入基本块标签，后面的指令从这里开始
        remember(out,keys,result); // 将实参及计算结果写入缓存条目
        if (contract) { // 这里处理标记 contract 为真的情况
            out.add("  %cache.evict = and i1 %cache.enabled, %cache.ok1"); // 按位与留下两边共同为 1 的位
            out.add("  %cache.cost = zext i1 %cache.evict to i32"); // 把判断结果转成整数，真为 1，假为 0
            out.add("  %cache.less = sub i32 %cache.credit, %cache.cost"); // 用左边的值减去右边的值
        } else out.add("  %cache.less = sub i32 %cache.credit, 1"); // 用左边的值减去右边的值
        out.add("  store i32 %cache.less, ptr "+credit); // 把这次更新的结果写回目标地址
        out.add("  "+terminator(done)); // 按 IR 格式写出这一行内容
        if (contract) { // 这里处理标记 contract 为真的情况
            Map<String,String> step=new LinkedHashMap<>(); // 用 step 保存对应关系，保留插入顺序
            step.put(states.get(1-rem),"%prior.a"); // 把这次算出的值记到 step，后面用同一名字就能取到
            step.put(states.get(rem),"%prior.b"); // 把 states[rem] 对应的值更新为 “%prior.b”
            List<String> continuation=body.lines.subList(0,body.lines.size()-1); // 单独取出末尾跳转之前的计算

            for (String line:continuation) step.put(line.substring(0,line.indexOf(" = ")),"%prior.v"+step.size()); // 从 continuation 中逐个取出 line
            out.addAll(List.of("p6cold:", // 将选中的内容一起加入 out
                    "  %prior.a = phi i32 [ "+a+", %entry ], [ "+step.get(updates.get(1-rem))+", %contract ]", // 为每条来边列出对应的值，运行时只取其中一个
                    "  %prior.b = phi i32 [ "+b+", %entry ], [ "+step.get(updates.get(rem))+", %contract ]", // 为每条来边列出对应的值，运行时只取其中一个
                    "  %prior.large = icmp sgt i32 %prior.b, 255", // 检查上一次的第二个数是否大于 255
                    "  br i1 %prior.large, label %contract, label %p6warm", // 数值还大就再做缩减，否则回到普通缓存路径
                    "contract:")); // 从这里开始写缩减步骤
            for (String line:continuation) out.add("  "+renameValues(line,step)); // 从 continuation 中逐个取出 line，复制这条指令，同时换成当前路径的新名字
            out.add("  br label %p6cold"); // 按 IR 格式写出这一行内容
            return String.join("\n",out)+"\n"; // 把这条专门处理取余的路径拼成完整文本
        } // 上面的情况会直接返回，其余情况继续往下判断
        Map<String,String> cold=new HashMap<>(); // 建表记录备用路径中的新名字
        cold.put("%entry","%p6cold"); // 登记替换关系，后面用 “%p6cold” 代替 “%entry”
        for (BasicBlock block:blocks.values()) { // 未命中时还得执行原循环，先给所有块和定义分配备用名字
            if (block!=entry) cold.put("%"+block.name,"%p6cold."+block.name); // 若 block 不等于 entry，就记住原名字对应的新值，改写后续引用时直接查表
            for (String line:block.lines) { // 逐行检查当前块的指令
                int at=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
                if (at>=0) cold.put(line.substring(0,at),"%cold."+line.substring(1,at)); // 若这行定义了新值，就记住原名字对应的新值，改写后续引用时直接查表
            } // 对 line 的处理结束，继续看下一项
        } // 对 block 的处理结束，继续看下一项
        for (BasicBlock block:blocks.values()) { // 再遍历一次，用完整的新旧名字表复制原来的各条指令
            out.add(cold.get("%"+block.name).substring(1)+":"); // 写入基本块标签，后面的指令从这里开始
            for (String line:block.lines) out.add("  "+renameValues(line,cold)); // 逐行检查当前块的指令，复制这条指令，同时换成当前路径的新名字
        } // 对 block 的处理结束，继续看下一项
        return String.join("\n",out)+"\n"; // 拼接带缓存和备用路径的最终函数体
    } // cacheLoop 处理完毕

    String definitions() { return tables.toString(); } // 输出本模块需要的缓存定义
} // RecursionCache 的定义到这里结束
