package impl; // 和其他优化类放在同一个包，方便共享类和方法

import java.util.*; // 引入存指令、查名字和去重用的集合
import java.util.regex.*; // 用正则从 IR 文本中提取操作数和标签
import static impl.IR.*; // 直接使用 IR 里的类型、指令匹配规则和图操作


final class LoopRotation { // 保留第一次判断，后面从体末直接决定是否再跑一轮
    private final Optimizer ir; // 保存共享的优化器，生成临时名和调用其他优化时用它
    LoopRotation(Optimizer ir) { this.ir = ir; } // 保存生成器，接入已有的控制流分析

    private record OrderedUpdate(String predicate,String active,String op) {} // 保存控制更新的谓词、生效值和运算种类
    private List<String> unitDistance(Map<String,OrderedUpdate> changes,Map<String,String> initial,String a,String b) { // 分析两个状态的相对步长与距离
        Map<String,Integer> step=new LinkedHashMap<>(); // 用 step 保存对应关系，保留插入顺序
        for (String key:List.of(a,b)) { // 逐个处理这几个候选项
            OrderedUpdate u=changes.get(key); // 查找需要修改的位置，用 key 定位
            Integer k=constant(u.active); // 检查 u.active 能否直接读成整数常量
            if (k==null || u.op==null) return null; // 如果 k 还没确定或 u.op 还没确定时，返回 null
            step.put(key,u.op.equals("add")?k:-k); // 把这次算出的值记到 step，后面用同一名字就能取到
        } // 对 key 的处理结束，继续看下一项
        int da=step.get(a), db=step.get(b); // 查出两个变量各自在被更新时会走多少
        if (changes.get(a).predicate.equals(changes.get(b).predicate) || // 两个变量要分别在相反的比较结果下更新
                da!=(changes.get(a).predicate.equals("slt")?1:-1) || da!=db) return null; // 没有找到合适的结果，交给调用者尝试其他办法
        String x=initial.get(a), y=initial.get(b); // 从入口取两个变量一开始的值
        List<String> code=new ArrayList<>(); // 准备存放将要生成的指令
        String less=ir.emit(code,"icmp slt i32 "+x+", "+y); // 判断 x 是否小于 y
        for (var item:changes.entrySet()) { // 逐项取出 changes 里的键和对应的值
            String k=item.getKey(), start=initial.get(k); // 取出本次要更新的变量名和它的初值
            boolean low=item.getValue().predicate.equals("slt"); // 看它是否在第一个数较小时才更新
            String value; // 准备存连续执行这些更新后的最终值
            if (k.equals(a) || k.equals(b)) value=k.equals(a)?y:x; // 若 k 与 a 相同或 k 与 b 相同，就 k 与 a 相同时取 y，否则取 x
            else { // 其余变量可以直接用相差的步数算出累计变化
                String distance=ir.emit(code,"sub i32 "+(low?y:x)+", "+(low?x:y)); // 用左边的值减去右边的值，结果记作 distance
                OrderedUpdate u=item.getValue(); // 取出当前表项中保存的值
                String increment=initial.getOrDefault(u.active,u.active); // 优先查从循环外传入的初值，查不到就用 u.active
                String delta=ir.emit(code,"mul i32 "+distance+", "+increment); // 让 distance 乘以 increment
                value=ir.emit(code,u.op+" i32 "+start+", "+delta); // 按选定的运算生成一条 IR，把结果名存入 value
            } // 这个分支到这里结束
            code.add(k+" = select i1 "+less+", i32 "+(low?value:start)+", i32 "+(low?start:value)); // 用 select 根据条件选出要保留的值
        } // 对 item 的处理结束，继续看下一项
        return code; // 把 unitDistance 得到的结果交回调用者
    } // unitDistance 处理完毕

    private boolean orderRun(Map<String,OrderedUpdate> changes, Map<String,String> defs, // 检查交替更新是否能按大小关系成段执行
                             String a,String b) { // a 和 b 是反复比较并决定哪边前进的两个变量
        if (changes.get(a).predicate.equals(changes.get(b).predicate)) return false; // 两者总在同一个条件下变化，就不符合这里的交替更新模式
        for (OrderedUpdate update:changes.values()) { // 逐个取出 changes 里保存的内容
            String delta=update.active; // 取出 update.active，作为变化量
            OrderedUpdate dep=changes.get(delta); // 查找需要修改的位置，用 delta 定位
            if (update.op==null || defs.containsKey(delta) || // 检查所需名字是否已经登记
                    (dep!=null && dep.predicate.equals(update.predicate))) return false; // 返回假，表示这个条件不成立
        } // 对 update 的处理结束，继续看下一项
        return true; // 返回真，表示这个条件成立
    } // orderRun 处理完毕

    private String pathLength(List<String> code,Map<String,OrderedUpdate> changes, // 推导同一条件下可连续执行的路径长度
                              Map<String,String> names,String a,String b) { // 用 names 取出这一轮开始时 a 和 b 的值
        String x=names.get(a), y=names.get(b); // 分别查两个比较对象在本轮对应的名字
        String lt=ir.emit(code,"icmp slt i32 "+x+", "+y); // 判断 x 是否小于 y
        String gap=ir.emit(code,"sub i32 "+y+", "+x); // 用 y 减去 x
        String neg=ir.emit(code,"sub i32 "+x+", "+y); // 用 x 减去 y
        String distance=ir.emit(code,"select i1 "+lt+", i32 "+gap+", i32 "+neg); // lt 为真时取 gap，否则取 neg
        Map<String,String> strides=new LinkedHashMap<>(); // 建表记录地址每轮移动的距离
        for (String key:List.of(a,b)) { // 逐个处理这几个候选项
            OrderedUpdate u=changes.get(key); // 查找需要修改的位置，用 key 定位
            boolean upward=key.equals(a)==u.predicate.equals("slt"); // 把变量位置和比较方向合起来，判断这一步会朝哪边移动
            String delta=renameValues(u.active,names); // 按新旧名字对照表改写当前用到的名字
            if (upward!=u.op.equals("add")) delta=ir.emit(code,"sub i32 0, "+delta); // 原运算的方向与需要的方向相反时，把增量取负
            strides.put(u.predicate,delta); // 记下地址每轮移动的距离，按 u.predicate 查找
        } // 对 key 的处理结束，继续看下一项
        String low=strides.get("slt"), high=strides.get("sgt"); // 分别取出小于和大于两种情况下的步长
        String stride=low.equals(high)?low:ir.emit(code,"select i1 "+lt+", i32 "+low+", i32 "+high); // 根据条件决定是否 lt 为真时取 low，否则取 high
        String safe=ir.emit(code,"icmp sgt i32 "+stride+", 0"); // 判断 stride 是否大于 0
        String den=ir.emit(code,"select i1 "+safe+", i32 "+stride+", i32 -1"); // 用 select 根据条件取值，结果记作 den
        String prev=ir.emit(code,"sub i32 "+distance+", 1"); // 用 distance 减去 1
        String extra=ir.emit(code,"udiv i32 "+prev+", "+den); // 按无符号数求 prev 除以 den 的商
        return ir.emit(code,"add i32 "+extra+", 1"); // 让 extra 加上 1，返回结果名
    } // pathLength 处理完毕

    private boolean groupOrderedSteps(BasicBlock head,BasicBlock body,Matcher branch) { // 合并关系保持不变时的多次有序更新
        int count=head.lines.size()-2; // 用循环头的指令数减去 2，算出次数
        if (count<2 || count>4 || body.lines.size()<3 || body.lines.size()>12) return false; // 只处理两到四个状态量，循环体长度还要在 3 到 12 行之间
        String test=head.lines.get(count); // 取出循环头的指令中下标为 count 的那一行
        if (!test.startsWith(branch.group(1)+" = icmp ne i32 ")) return false; // 检查匹配到的操作数是否符合要求，满足条件时返回假
        Matcher cmp=COMPARE.matcher(test.substring(test.indexOf(" = ")+3)); // 尝试提取比较方式和左右两个操作数
        if (!cmp.matches() || cmp.group(2).equals(cmp.group(3))) return false; // 如果没有匹配到整数比较或左操作数与右操作数相同，就返回假
        String a=cmp.group(2), b=cmp.group(3); // 从匹配结果中分别取出左操作数、右操作数
        Map<String,String> defs=new LinkedHashMap<>(); // 建表记录每个名字对应的定义
        for (String line:body.lines.subList(0,body.lines.size()-1)) { // 逐行检查计算部分，最后一条跳转单独处理
            int split=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            if (split<0 || !safeArithmetic(line.substring(split+3)) || line.contains("undef") || line.contains("poison")) return false; // 检查是否包含需要检查的内容，有一项不合要求就返回假
            defs.put(line.substring(0,split),line.substring(split+3)); // 按结果名记住生成它的指令，方便稍后反查
        } // 对 line 的处理结束，继续看下一项
        Map<String,OrderedUpdate> changes=new LinkedHashMap<>(); // 建表记录需要修改的位置
        Map<String,String> state=new LinkedHashMap<>(), initialValues=new LinkedHashMap<>(); // 分别记录本轮各状态的值、initialValues
        BasicBlock before=head.predecessors.get(head.predecessors.get(0)==body?1:0); // 取出对应的前驱，检查从哪里进入当前块
        List<String> code=new ArrayList<>(); // 准备存放将要生成的指令
        for (int i=0;i<count;i++) { // 循环变量 i 从 0 开始，i 小于 count 时继续
            String phi=head.lines.get(i); // 取出循环头的指令中下标为 i 的那一行
            if (!phi.contains(" = phi i32 ") || phi.contains("undef")) return false; // 如果 phi 中没有 “= phi i32”或 phi 中有 “undef”，就返回假
            String key=phi.substring(0,phi.indexOf(" = ")), next=edgeValue(phi,body.name); // 取 phi 定义的变量，以及从循环体带回来的下一个值
            String start=edgeValue(phi,before.name); // 从 phi 中找出来自前置块的标签的值
            if (next==null || start==null) return false; // 如果 next 还没确定或 start 还没确定时，返回假
            initialValues.put(key,start); // 在 initialValues 中记录 key 对应 start
            String update=defs.getOrDefault(next,""), neutral=key, operation=null; // 找出更新式，先把变量自己当作条件不成立时保留的值
            Matcher op=BINARY.matcher(update); // 按整数二元运算的格式匹配，提取运算符和左右两项
            if (op.matches() && op.group(2).equals(key) && (op.group(1).equals("add") || op.group(1).equals("sub"))) { // 这里处理匹配到整数二元运算且左操作数与 key 相同且操作是 add 或操作是 sub 的情况
                neutral="0"; // 把 neutral 设为 0
                operation=op.group(1); // 从匹配结果中取出运算符
                update=defs.getOrDefault(op.group(3),""); // 优先查每个名字对应的定义，查不到就用空串
            } // 这个分支到这里结束
            Matcher pick=CHOICE.matcher(update); // 尝试匹配整数 select
            if (!pick.matches()) return false; // 如果没有匹配到整数 select，就返回假
            Matcher order=COMPARE.matcher(defs.getOrDefault(pick.group(1),"")); // 尝试提取比较方式和左右两个操作数
            if (!order.matches() || !order.group(1).startsWith("s")) return false; // 如果没有匹配到整数比较或 order.group(1) 不以“s”开头，就返回假
            boolean reversed=order.group(2).equals(b) && order.group(3).equals(a); // 判断左操作数与 b 相同且右操作数与 a 相同
            if (!reversed && (!order.group(2).equals(a) || !order.group(3).equals(b))) return false; // 如果标记 reversed 为假且左操作数与 a 不同或右操作数与 b 不同，就返回假
            boolean less=order.group(1).startsWith("sl")!=reversed; // 操作数如果交换过，比较方向也要跟着调过来
            boolean invert=pick.group(2).equals(neutral); // 记下真时的值和 neutral 是否相同
            if (!invert && !pick.group(3).equals(neutral)) return false; // 如果标记 invert 为假且假时的值与 neutral 不同，就返回假
            changes.put(key,new OrderedUpdate(less!=invert?"slt":"sgt",pick.group(invert?3:2),operation)); // 记下需要修改的位置，按 key 查找
            String fresh=ir.fresh(); // 分配一个新的 %p6opt 名字，避免和原有结果冲突
            state.put(key,fresh); // 把 key 对应的值更新为 fresh
            String back="[ "+next+", %"+body.name+" ]"; // 把各部分拼成 back 所需的文本
            code.add(fresh+phi.substring(phi.indexOf(" = ")).replace(back,"[ "+key+", %"+head.name+" ]")); // 把结果名和改写后的表达式拼成一条指令
        } // 本轮处理完，更新 i 再检查循环条件
        if (!state.containsKey(a) || !state.containsKey(b)) return false; // 如果 state 中没有 a 或 state 中没有 b，就返回假
        boolean repeat=orderRun(changes,defs,a,b); // 检查交替更新是否能按大小关系成段执行
        List<String> direct=repeat?unitDistance(changes,initialValues,a,b):null; // 分析两个状态的相对步长与距离，条件不符就留空
        if (direct!=null) { // 这里处理 direct 已经有值的情况
            direct.add(test); // 把 test 加入 direct
            direct.add("br label %"+branch.group(3)); // 无条件跳到 branch.group 块
            head.lines=direct; // 把整理后的指令写回 head 块
            return true; // 告诉调用者这次尝试成功了
        } // 上面的情况会直接返回，其余情况继续往下判断
        boolean dependent=changes.containsKey(changes.get(a).active) || changes.containsKey(changes.get(b).active); // 检查两个变量的步长是否还依赖循环里的其他更新
        int width=!repeat?4:dependent?8:2; // 标记 repeat 为假时取 4，否则取 dependent?8:2
        for (int step=0;step<width;step++) { // 循环变量 step 从 0 开始，step 小于 width 时继续
            Map<String,String> names=new LinkedHashMap<>(state); // 复制本轮各状态的值，后面的修改只影响这份副本
            String scale=repeat && step==0?pathLength(code,changes,names,a,b):null; // 推导同一条件下可连续执行的路径长度，条件不符就留空
            names.put(branch.group(1),"true"); // 登记替换关系，后面用真代替 branch 匹配出的第 1 项
            for (var def:defs.entrySet()) names.put(def.getKey(),ir.emit(code,renameValues(def.getValue(),names))); // 逐项取出 defs 里的键和对应的值，记住原名字对应的新值，改写后续引用时直接查表
            for (var entry:changes.entrySet()) { // 逐项取出 changes 里的键和对应的值
                OrderedUpdate u=entry.getValue(); // 取出当前表项中保存的值
                String key=entry.getKey(), initial=names.get(key); // 找到本次要改的变量和它在这一轮开始时的值
                String cond=ir.emit(code,"icmp "+u.predicate+" i32 "+names.get(a)+", "+names.get(b)); // 按原来的比较方式生成新的判断结果
                String active=renameValues(u.active,names); // 按新旧名字对照表改写当前用到的名字
                if (scale!=null) active=ir.emit(code,"mul i32 "+active+", "+scale); // 若 scale 已经有值，就让 active 乘以 scale
                if (u.op!=null) active=ir.emit(code,u.op+" i32 "+initial+", "+active); // 若 u.op 已经有值，就按选定的运算生成一条 IR，把结果名存入 active
                String value=ir.emit(code,"select i1 "+cond+", i32 "+active+", i32 "+initial); // cond 为真时取 active，否则取 initial
                state.put(key,value); // 把 key 对应的值更新为 value
            } // 对 entry 的处理结束，继续看下一项
        } // 本轮处理完，更新 step 再检查循环条件
        state.forEach((k,v)->code.add(k+" = add i32 "+v+", 0")); // 依次处理 state 中的每个条目
        code.add(test); // 把 test 加入 code
        code.add("br i1 "+branch.group(1)+", label %"+head.name+", label %"+branch.group(3)); // 按条件把控制流接到真、假两个目标
        head.lines=code; // 把整理后的指令写回 head 块
        return true; // 告诉调用者这次尝试成功了
    } // groupOrderedSteps 处理完毕

    private void rotateIdentityStore(BasicBlock head,BasicBlock body,Matcher branch,ProvenRead witness) { // 检查循环中的读取及原值写回，重排访问
        int p=head.lines.size()-4, k=body.lines.size()-4; // 分别定位循环头和循环体末尾倒数第四条指令
        if (p<1 || p>4 || k<0 || k>16) return; // 出现“p 小于 1”等情况之一就提前返回
        String address=head.lines.get(p), other=body.lines.get(k); // 取出两处算地址的指令，看它们是不是在访问同一个位置
        if (!address.contains(" = getelementptr ") || !other.contains(" = getelementptr ")) return; // 检查指针及访问位置，有一项不合要求就提前返回
        String first=address.substring(0,address.indexOf(" = ")), second=other.substring(0,other.indexOf(" = ")); // 取出这两条地址指令各自定义的指针名
        Matcher a=READ32.matcher(head.lines.get(p+1)), b=READ32.matcher(body.lines.get(k+1)); // 分别匹配整数读取和整数读取
        if (!a.matches() || !b.matches() || !a.group(2).equals(first) || !b.group(2).equals(second)) return; // 检查整数读取的格式和操作数，有一项不合要求就提前返回
        String middle=a.group(1), result=b.group(1); // 从匹配结果中分别取出读出的结果名、读出的结果名
        if (!body.lines.get(k+2).equals("store i32 "+result+", ptr "+first)) return; // 检查指针及访问位置，满足条件时提前返回
        Map<String,String> updates=new LinkedHashMap<>(); // 建表记录更新方式
        String state=null, test=head.lines.get(p+2), prefix=branch.group(1)+" = icmp ne i32 "; // 先取出跳转前的比较，再找它比较的是哪个循环变量
        for (String phi:head.lines.subList(0,p)) { // 逐行检查这一段指令
            if (!phi.contains(" = phi i32 ")) return; // 如果 phi 中没有 “= phi i32”，就提前返回
            String name=phi.substring(0,phi.indexOf(" = ")), back=edgeValue(phi,body.name); // 分开取出 phi 定义的值和原循环体传回来的值
            if (back==null || back.equals("undef")) return; // 如果 back 还没确定或 back 与 “undef” 相同，就提前返回
            updates.put(name,back); // 记下更新方式，按 name 查找
            if (test.equals(prefix+name+", "+middle) || test.equals(prefix+middle+", "+name)) state=name; // 比较的两项可以左右互换，两种写法都要认
        } // 对 phi 的处理结束，继续看下一项
        if (state==null || !updates.get(state).equals(result) || // 检查所需信息是否齐全
                !renameValues(address,Map.of(first,second,state,middle)).equals(other)) return; // 提前结束当前方法
        Matcher use=REGISTER.matcher(address); // 准备找出这段文字里所有以 % 开头的名字
        while (use.find()) if (updates.containsKey(use.group()) && !use.group().equals(state)) return; // 在这条指令里继续查找寄存器名
        for (String line:body.lines.subList(0,k)) { // 逐行检查这一段指令
            int at=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            if (at<0 || line.contains("undef") || line.contains("poison")) return; // 如果这行没有定义新值或 line 中有 “undef”或 line 中有 “poison”，就提前返回
            if (safeArithmetic(line.substring(at+3))) continue; // 如果算术操作允许提前执行，就跳过这一项
            Matcher load=READ32.matcher(line); // 尝试匹配整数读取
            if (!load.matches() || !witness.permits(body,load.group(2))) return; // 如果没有匹配到整数读取或 permits 的检查未通过，就提前返回
        } // 对 line 的处理结束，继续看下一项
        Map<String,String> names=new LinkedHashMap<>(); // 建表记录原名和新值的对应关系
        List<String> out=new ArrayList<>(); // 准备存放新生成的指令
        for (String phi:head.lines.subList(0,p)) { // 逐行检查这一段指令
            String name=phi.substring(0,phi.indexOf(" = ")), value=updates.get(name), start=ir.fresh(); // 查出当前变量以及本轮应该给它的新值
            names.put(name,start); // 登记替换关系，后面用 start 代替 name
            String rhs=phi.substring(name.length()); // 跳过等号和空格，只保留右侧的计算内容
            if (!name.equals(state)) rhs=rhs.replace("[ "+value+", %"+body.name+" ]","[ "+name+", %"+body.name+" ]"); // 若 name 与 state 不同，就只替换指定的那段文本，其他内容保持不变
            out.add(start+rhs); // 把 start+rhs 加入 out
        } // 对 phi 的处理结束，继续看下一项
        names.put(first,ir.fresh()); // 为这份副本中的结果分配新名字，避免和原定义冲突
        String active=ir.fresh(); // 分配一个新的 %p6opt 名字，避免和原有结果冲突
        names.put(branch.group(1),active); // 登记替换关系，后面用 active 代替 branch 匹配出的第 1 项
        out.add(renameValues(address,names)); // 复制这条指令，同时换成当前路径的新名字
        out.add(renameValues(head.lines.get(p+1),names)); // 复制这条指令，同时换成当前路径的新名字
        if (p>1 || k>0) out.add(renameValues(test,names)); // 若 p 大于 1 或 k 大于 0，就复制这条指令，同时换成当前路径的新名字
        out.add(renameValues(other,Map.of(second,first))); // 复制这条指令，同时换成当前路径的新名字
        out.add(renameValues(body.lines.get(k+1),Map.of(second,first))); // 复制这条指令，同时换成当前路径的新名字
        for (String line:body.lines.subList(0,k)) out.add(renameValues(line,names)); // 逐行检查这一段指令，复制这条指令，同时换成当前路径的新名字
        out.add(renameValues(body.lines.get(k+2),names)); // 复制这条指令，同时换成当前路径的新名字
        for (var update:updates.entrySet()) { // 逐项取出 updates 里的键和对应的值
            String name=update.getKey(); // 取出当前表项的键，定位对应的结果名
            if (!name.equals(state)) out.add(name+" = select i1 "+active+", i32 "+ // name 与 state 不同时，复制这条指令，同时换成当前路径的新名字
                    renameValues(update.getValue(),names)+", i32 "+names.get(name)); // 条件成立就用改名后的新值，否则沿用这轮开始时的旧值
        } // 对 update 的处理结束，继续看下一项
        out.add(state+" = add i32 "+result+", 0"); // 加零让值保持不变，同时保留原来的结果名
        out.add(prefix+middle+", "+result); // 按 IR 格式写出这一行内容
        out.add(terminator(head)); // 把循环头的末行加入 out
        head.lines=out; // 把整理后的指令写回 head 块
        body.lines=new ArrayList<>(List.of(terminator(body))); // 把整理后的指令写回 body 块
    } // rotateIdentityStore 处理完毕

    private void batchFixedPoint(BasicBlock head,BasicBlock body) { // 尝试合并反复更新直至状态稳定的步骤
        int n=head.lines.size(); // 统计循环头的指令数
        String phi=head.lines.get(0); // 取出第一条指令，检查块头的合流值
        if (n<5 || n>10 || !phi.contains(" = phi i32 ")) return; // 如果 n 小于 5 或 n 大于 10 或 phi 中没有 “= phi i32”，就提前返回
        String state=phi.substring(0,phi.indexOf(" = ")), result=edgeValue(phi,body.name); // 找出反复更新的状态和每轮传回的计算结果
        if (result==null || state.equals(result)) return; // 如果 result 还没确定或 state 与 result 相同，就提前返回
        String test=head.lines.get(n-2); // 取出循环头的指令中下标为 n-2 的那一行
        Matcher link=COND.matcher(terminator(head)); // 尝试提取分支条件以及真、假两个去向
        if (!link.matches() || !test.startsWith(link.group(1)+" = icmp ne i32 ")) return; // 检查条件跳转的格式和操作数，有一项不合要求就提前返回
        Matcher cmp=COMPARE.matcher(test.substring(test.indexOf(" = ")+3)); // 尝试提取比较方式和左右两个操作数
        if (!cmp.matches() || !((state.equals(cmp.group(2)) && result.equals(cmp.group(3))) || // 检查整数比较的格式和操作数
                (state.equals(cmp.group(3)) && result.equals(cmp.group(2))))) return; // 提前结束当前方法
        List<String> transfer=head.lines.subList(1,n-2); // 取出当前需要处理的那一段指令
        boolean read=false,built=false; // 分别记录有没有从内存读取，以及有没有算出目标值
        for (String s:transfer) { // 从 transfer 中逐个取出 s
            int at=s.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            if (at<0 || s.contains("undef") || s.contains("poison")) return; // 如果这行没有定义新值或 s 中有 “undef”或 s 中有 “poison”，就提前返回
            if (READ32.matcher(s).matches()) read=true; // 若匹配到整数读取，就把 read 标为真
            else if (!safeArithmetic(s.substring(at+3))) return; // 如果算术操作不能直接提前执行，就提前返回
            built|=s.substring(0,at).equals(result); // 把这项标记合并到 built
        } // 对 s 的处理结束，继续看下一项
        if (!read || !built) return; // 如果还没读过内存或标记 built 为假，就提前返回
        String input=ir.fresh(); // 分配一个新的 %p6opt 名字，避免和原有结果冲突
        List<String> code=new ArrayList<>(); // 准备存放将要生成的指令
        code.add(input+phi.substring(phi.indexOf(" = "))); // 把结果名和改写后的表达式拼成一条指令
        for (int j=1;j<4;j++) { // 循环变量 j 从 1 开始，j 小于 4 时继续
            Map<String,String> names=new LinkedHashMap<>(); // 建表记录原名和新值的对应关系
            names.put(state,input); // 登记替换关系，后面用 input 代替 state
            for (String s:transfer) { // 从 transfer 中逐个取出 s
                names.put(s.substring(0,s.indexOf(" = ")),ir.fresh()); // 为这份副本中的结果分配新名字，避免和原定义冲突
                code.add(renameValues(s,names)); // 复制这条指令，同时换成当前路径的新名字
            } // 对 s 的处理结束，继续看下一项
            input=names.get(result); // 查出 result 在替换表里对应的新值
        } // 本轮处理完，更新 j 再检查循环条件
        code.add(state+" = add i32 "+input+", 0"); // 加零让值保持不变，同时保留原来的结果名
        code.addAll(head.lines.subList(1,n)); // 将选中的内容一起加入 code
        head.lines=code; // 把整理后的指令写回 head 块
    } // batchFixedPoint 处理完毕

    private void placeBody(Map<String,BasicBlock> blocks,BasicBlock head,BasicBlock body) { // 在输出顺序中把循环体放到循环头之前
        Map<String,BasicBlock> ordered=new LinkedHashMap<>(); // 建表记录调整后的基本块顺序
        for (BasicBlock b:blocks.values()) { // 按原先的基本块顺序把改过的循环接回去
            if (b==head) ordered.put(body.name,body); // 若 b 等于 head，就按新的先后顺序放入 body
            if (b!=body) ordered.put(b.name,b); // 若 b 不等于 body，就按新的先后顺序放入 b
        } // 对 b 的处理结束，继续看下一项
        blocks.clear(); // 先清空旧的块表，马上按新顺序放回
        blocks.putAll(ordered); // 用新顺序重建块表
        rebuildPredecessors(blocks); // 按当前的跳转目标重新登记每个基本块的前驱
    } // placeBody 处理完毕

    private String transferGuard(List<String> lines,String condition,String index,String next, // 代入指定下标重建条件及其依赖计算
                                 String change,boolean leading,String value) { // leading 表示是否先更新下标再判断，value 是这次要代入的下标
        Map<String,String> m=new LinkedHashMap<>(); // 用 m 保存对应关系，保留插入顺序
        m.put(index,value); // 在 m 中记录 index 对应 value
        if (leading) m.put(next,ir.emit(lines,renameValues(change,m))); // 若标记 leading 为真，就把对应关系存进 m，稍后按键查找
        return ir.emit(lines,renameValues(condition,m)); // 换成这份副本的名字，再生成对应的指令，返回结果名
    } // transferGuard 处理完毕

    boolean foldGuardedStore(Map<String,BasicBlock> blocks,BasicBlock head) { // 匹配受条件控制的写入并合并控制流
        boolean leading=head.lines.size()==4; // 判断循环头的指令正好有 4 条
        if (head.predecessors.size()!=2 || (!leading && head.lines.size()!=3)) return false; // 检查块的前驱和跳转关系，有一项不合要求就放弃这次改写
        String phi=head.lines.get(0); // 取出第一条指令，检查块头的合流值
        int at=phi.indexOf(" = phi i32 "); // 查找“= phi i32”首次出现的位置
        if (at<1) return false; // 如果 at 小于 1，就放弃这次改写
        String index=phi.substring(0,at); // 取等号左侧定义的结果名
        Matcher guard=COND.matcher(terminator(head)); // 尝试提取分支条件以及真、假两个去向
        if (!guard.matches() || !head.lines.get(leading?2:1).startsWith(guard.group(1)+" = icmp ")) return false; // 检查条件跳转的格式和操作数，有一项不合要求就放弃这次改写
        BasicBlock test=blocks.get(guard.group(2)),exit=blocks.get(guard.group(3)); // 跳转为真时还要继续检查，为假时从另一个出口离开
        if (test==head || exit==head || exit==test || test.predecessors.size()!=1 || test.lines.size()!=(leading?4:5) // 检查块的前驱和跳转关系
                || exit.predecessors.size()!=2 || exit.lines.size()<3) return false; // 未满足 foldGuardedStore 的要求，交回调用者处理
        List<String> code=new ArrayList<>(test.lines); // 复制测试结果的指令，后面的修改只影响这份副本
        if (leading) code.add(0,head.lines.get(1)); // 若标记 leading 为真，就把循环头的第 2 行加入 code
        Matcher check=COND.matcher(terminator(test)); // 尝试提取分支条件以及真、假两个去向
        if (!check.matches() || !check.group(3).equals(exit.name) || !code.get(3).startsWith(check.group(1)+" = icmp ")) return false; // 检查条件跳转的格式和操作数，有一项不合要求就放弃这次改写
        BasicBlock body=blocks.get(check.group(2)); // 找到条件成立时会进入的块
        if (body==test || body==head || body==exit || body.predecessors.size()!=1 || body.lines.size()!=3 // 检查块的前驱和跳转关系
                || !terminator(body).equals("br label %"+head.name) || !head.predecessors.contains(body)) return false; // 未满足 foldGuardedStore 的要求，交回调用者处理
        String next=edgeValue(phi,body.name); // 从 phi 中找出来自循环体的标签的值
        if (next==null || !code.get(0).startsWith(next+" = ")) return false; // 检查所需信息是否齐全，有一项不合要求就放弃这次改写
        Matcher op=BINARY.matcher(code.get(0).substring(next.length()+3)); // 按整数二元运算的格式匹配，提取运算符和左右两项
        if (!op.matches() || !op.group(2).equals(index) || !(op.group(1).equals("add") || op.group(1).equals("sub"))) return false; // 检查整数二元运算的格式和操作数，有一项不合要求就放弃这次改写
        String[] from=code.get(1).split(" = ",2),to=body.lines.get(0).split(" = ",2), // 分别拆出从哪里读和准备往哪里写
                finalTo=exit.lines.get(0).split(" = ",2); // 同时取出循环结束时最后一次写入的目标
        if (from.length!=2 || to.length!=2 || finalTo.length!=2 || !to[1].equals(finalTo[1])) return false; // 检查长度和下标是否合法，有一项不合要求就放弃这次改写
        Matcher addr=ARRAY_GEP.matcher(from[1]), dest=ARRAY_GEP.matcher(to[1]); // 分别匹配数组元素寻址和数组元素寻址
        if (!addr.matches() || !dest.matches() || !addr.group(3).equals(next) || !dest.group(3).equals(index) // 检查数组元素寻址的格式和操作数
                || !addr.group(1).equals(dest.group(1)) || !addr.group(2).equals(dest.group(2))) return false; // 未满足 foldGuardedStore 的要求，交回调用者处理
        Matcher load=READ32.matcher(code.get(2)),move=WRITE32.matcher(body.lines.get(1)), // 分别匹配整数读取和整数写入和整数写入
                last=WRITE32.matcher(exit.lines.get(1)); // 识别出口处的最后一次存储
        if (!load.matches() || !move.matches() || !last.matches() || !load.group(2).equals(from[0]) // 检查整数读取、整数写入的格式和操作数
                || !move.group(2).equals(to[0]) || !move.group(1).equals(load.group(1)) // 核对写入地址和数据，确保把刚读到的元素搬到目标位置
                || !last.group(2).equals(finalTo[0])) return false; // 未满足 foldGuardedStore 的要求，交回调用者处理
        BasicBlock before=head.predecessors.get(head.predecessors.get(0)==body?1:0); // 取出对应的前驱，检查从哪里进入当前块
        if (before==head || before==exit || !terminator(before).equals("br label %"+head.name)) return false; // 检查块末跳转是否符合预期，有一项不合要求就放弃这次改写
        String initial=edgeValue(phi,before.name); // 从 phi 中找出来自前置块的标签的值
        if (initial==null || initial.equals("undef")) return false; // 如果 initial 还没确定或 initial 与 “undef” 相同，就放弃这次改写
        for (BasicBlock q:blocks.values()) if (q!=head) for (String line:q.lines) { // 扫描循环头之外的代码，防止移动后还有人依赖旧的判断
            Matcher reg=REGISTER.matcher(line); // 准备找出这段文字里所有以 % 开头的名字
            while (reg.find()) { // 在这条指令里继续查找寄存器名
                if (reg.group().equals(guard.group(1))) return false; // 如果当前寄存器名与分支条件相同，就放弃这次改写
                if (leading && q!=test && q!=body && reg.group().equals(next)) return false; // 检查匹配到的操作数是否符合要求，满足条件时放弃这次改写
            } // 重新检查循环条件，决定是否继续
        } // 对 line 的处理结束，继续看下一项
        String predicate=head.lines.get(leading?2:1).split(" = ",2)[1]; // 按先更新还是先判断，取出对应行的条件表达式
        int n=before.lines.size(); // 统计前置块的指令数
        if (n<3) return false; // 如果 n 小于 3，就放弃这次改写
        Matcher read=READ32.matcher(before.lines.get(n-2)); // 尝试匹配整数读取
        if (!read.matches() || !last.group(1).equals(read.group(1)) || // 检查整数读取的格式和操作数
                !before.lines.get(n-3).equals(read.group(2)+" = "+renameValues(to[1],Map.of(index,initial)))) return false; // 未满足 foldGuardedStore 的要求，交回调用者处理
        String compare=code.get(3).substring(check.group(1).length()+3); // 跳过等号和空格，只保留右侧的计算内容
        String change=code.get(0).substring(next.length()+3); // 跳过等号和空格，只保留右侧的计算内容
        String cursor=ir.fresh(); // 分配一个新的 %p6opt 名字，避免和原有结果冲突
        BasicBlock end=new BasicBlock("p6restore"+ir.nextOptimized++); // 新建保存 end 路径指令的基本块
        before.lines.remove(n-1); // 从 before.lines 去掉 n-1
        String initOK=transferGuard(before.lines,predicate,index,next,change,leading,initial); // 代入指定下标重建条件及其依赖计算
        BasicBlock first=new BasicBlock("p6initial"+ir.nextOptimized++); // 新建保存 first 路径指令的基本块
        BasicBlock begin=new BasicBlock("p6commit"+ir.nextOptimized++); // 新建保存 begin 路径指令的基本块
        before.lines.add("br i1 "+initOK+", label %"+first.name+", label %"+exit.name); // 条件为真就去 first，否则去 exit
        Map<String,String> clone=new LinkedHashMap<>(); // 建表记录复制时的替换关系
        clone.put(index,initial); // 登记替换关系，后面用 initial 代替 index
        for (String line:code.subList(0,4)) { // 从 code.subList(0,4) 中逐个取出 line
            clone.put(line.split(" = ",2)[0],ir.fresh()); // 为这份副本中的结果分配新名字，避免和原定义冲突
            first.lines.add(renameValues(line,clone)); // 复制这条指令，同时换成当前路径的新名字
        } // 对 line 的处理结束，继续看下一项
        first.lines.add("br i1 "+clone.get(check.group(1))+", label %"+begin.name+", label %"+exit.name); // 条件为真就去 begin，否则去 exit
        begin.lines.add("store i32 "+clone.get(load.group(1))+", ptr "+read.group(2)); // 把这次更新的结果写回目标地址
        String start=clone.get(next); // 查找复制时的替换关系，用 next 定位
        begin.lines.add("br label %"+head.name); // 让当前块直接跳到 head
        head.lines.clear(); // 清空循环头的指令，避免沿用上次的记录
        head.lines.add(cursor+" = phi i32 [ "+start+", %"+begin.name+" ], [ "+next+", %"+test.name+" ]"); // 为每条来边列出对应的值，运行时只取其中一个
        String valid=transferGuard(head.lines,predicate,index,next,change,leading,cursor); // 代入指定下标重建条件及其依赖计算
        head.lines.add("br i1 "+valid+", label %"+test.name+", label %"+end.name); // 条件为真就去 test，否则去 end
        code.remove(code.size()-1); // 从 code 去掉 code.size()-1
        code.addAll(body.lines.subList(0,2)); // 将选中的内容一起加入 code
        code.replaceAll(x->renameValues(x,Map.of(index,cursor))); // 按新的替换关系逐项改写 code
        code.add("br i1 "+check.group(1)+", label %"+head.name+", label %"+end.name); // 条件为真就去 head，否则去 end
        String position=cursor; // 把 cursor 作为位置
        test.lines=code; // 把整理后的指令写回 test 块
        String ptr=ir.emit(end.lines,renameValues(to[1],Map.of(index,position))); // 换成这份副本的名字，再生成对应的指令
        end.lines.add("store i32 "+last.group(1)+", ptr "+ptr); // 把这次更新的结果写回目标地址
        end.lines.add("br label %"+exit.name); // 让当前块直接跳到 exit
        exit.lines.remove(1); // 从 exit.lines 去掉 1
        exit.lines.add(0,index+" = phi i32 [ "+initial+", %"+before.name+" ], [ "+initial+", %"+first.name+" ], [ "+position+", %"+end.name+" ]"); // 把初次进入和回跳时的值合到一起
        blocks.remove(body.name); // 从块表移除已被替代的循环体的标签
        for (BasicBlock q:List.of(first,begin,end)) blocks.put(q.name,q); // 逐个处理这几个新块，按名字登记到块表，把 q 按标签加入块表

        return true; // 告诉调用者这次尝试成功了
    } // foldGuardedStore 处理完毕

    void rotateLoops(Map<String,BasicBlock> blocks) { // 第一次判断仍要保留，否则一开始条件就为假时，循环体也会被错误执行一次
        rebuildPredecessors(blocks); // 按当前的跳转目标重新登记每个基本块的前驱
        ProvenRead witness=new ProvenRead(blocks); // 利用数组容量和已知下标约束检查读取
        for (BasicBlock head:new ArrayList<>(blocks.values())) { // 在块表副本上逐块检查，允许中途增删原图里的块
            if (!blocks.containsKey(head.name) || head.predecessors.size()!=2) continue; // 如果 blocks 中没有循环头的标签或循环头的前驱并非恰好 2 个，就跳过这一项
            Matcher branch=COND.matcher(terminator(head)); // 尝试提取分支条件以及真、假两个去向
            if (!branch.matches()) continue; // 如果没有匹配到条件跳转，就跳过这一项
            BasicBlock body=blocks.get(branch.group(2)); // 找到条件成立时会进入的块
            if (body==head || body.predecessors.size()!=1 || !terminator(body).equals("br label %"+head.name) // 检查块的前驱和跳转关系
                    || !head.predecessors.contains(body) || body.lines.get(0).contains(" = phi ")) continue; // 跳过本轮剩下的代码，继续下一轮
            if (branch.group(2).equals(branch.group(3))) continue; // 如果真分支标签与假分支标签相同，就跳过这一项
            if (groupOrderedSteps(head,body,branch)) { // 这里处理 groupOrderedSteps 的检查通过的情况
                blocks.remove(body.name); // 从块表移除已被替代的循环体的标签
                rebuildPredecessors(blocks); // 按当前的跳转目标重新登记每个基本块的前驱
                continue; // 跳过本轮剩下的代码，继续下一轮
            } // 这个分支到这里结束
            if (body.lines.size()>=2 && body.lines.size()<=5 // 检查整数读取的格式和操作数
                    && head.lines.stream().anyMatch(s->READ32.matcher(s).matches()) // 这里还要检查循环头里有没有读取整数的指令
                    && ir.branches.speculatable(body)) { // 另外还要判断 speculatable 的检查通过
                head.lines.addAll(head.lines.size()-1,body.lines.subList(0,body.lines.size()-1)); // 把 head.lines.size()-1 接到 head 块
                head.lines.replaceAll(s->s.replace(", %"+body.name+" ]",", %"+head.name+" ]")); // 按新的替换关系逐项改写 head.lines
                head.lines.set(head.lines.size()-1,"br i1 "+branch.group(1)+", label %"+head.name+", label %"+branch.group(3)); // 按条件把控制流接到真、假两个目标
                blocks.remove(body.name); // 从块表移除已被替代的循环体的标签
                rebuildPredecessors(blocks); // 按当前的跳转目标重新登记每个基本块的前驱
                continue; // 跳过本轮剩下的代码，继续下一轮
            } // 这个分支到这里结束
            rotateIdentityStore(head,body,branch,witness); // 检查循环中的读取及原值写回，重排访问
            if (body.lines.size()==1) { // 这里处理循环体的指令正好有 1 条的情况
                batchFixedPoint(head,body); // 尝试合并反复更新直至状态稳定的步骤
                head.lines.replaceAll(s->s.replace(", %"+body.name+" ]",", %"+head.name+" ]")); // 按新的替换关系逐项改写 head.lines
                head.lines.set(head.lines.size()-1,"br i1 "+branch.group(1)+", label %"+head.name+", label %"+branch.group(3)); // 按条件把控制流接到真、假两个目标
                blocks.remove(body.name); // 从块表移除已被替代的循环体的标签
                rebuildPredecessors(blocks); // 按当前的跳转目标重新登记每个基本块的前驱
                continue; // 跳过本轮剩下的代码，继续下一轮
            } // 这个分支到这里结束
            BasicBlock before=head.predecessors.get(head.predecessors.get(0)==body?1:0); // 取出对应的前驱，检查从哪里进入当前块
            if (before==head || !terminator(before).equals("br label %"+head.name)) continue; // 检查块末跳转是否符合预期，有一项不合要求就跳到下一轮
            Map<String,String> init=new LinkedHashMap<>(), next=new LinkedHashMap<>(), types=new LinkedHashMap<>(); // 分别记录初始值、下一轮使用的值、变量类型
            Set<String> temps=new HashSet<>(); // 用集合记录临时变量
            List<String> test=new ArrayList<>(); // 新建 test 列表，按处理顺序存放结果
            boolean safe=true; // 把 safe 标为真
            for (String line:head.lines.subList(0,head.lines.size()-1)) { // 逐行检查计算部分，最后一条跳转单独处理
                int eq=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
                if (eq<0) {safe=false;break;} // 这行没有定义新值时，把 safe 标为假，停止这次查找
                String name=line.substring(0,eq), rhs=line.substring(eq+3); // 分开取出结果名和判断前要执行的计算
                if (rhs.startsWith("phi ")) { // 这里处理这条指令是 phi 的情况
                    String a=edgeValue(line,before.name), b=edgeValue(line,body.name); // 分别查首次进入和从循环体回到这里时送来的值
                    if (a==null || b==null) {safe=false;break;} // a 还没确定或 b 还没确定时，把 safe 标为假，停止这次查找
                    types.put(name,rhs.substring(4,rhs.indexOf(" [ "))); // 记下变量类型，按 name 查找
                    init.put(name,a); // 把 name 对应的值更新为 a
                    next.put(name,b); // 把 name 对应的值更新为 b
                } else { // 其余计算要能安全地挪到入口和循环尾分别执行
                    if (!reusable(rhs)) {safe=false;break;} // 这条计算不能直接复用时，把 safe 标为假，停止这次查找
                    temps.add(name); // 把 name 加入 temps
                    test.add(line); // 把当前项加入测试结果
                } // 这个分支到这里结束
            } // 对 line 的处理结束，继续看下一项
            if (!safe || test.size()>10 || !temps.contains(branch.group(1))) continue; // 如果还不能保证安全或测试结果的数量大于 10 或 temps 中没有分支条件，就跳过这一项
            if (body.lines.size()<5 || next.values().stream().anyMatch(types::containsKey)) continue; // 检查块中指令数量和结构，有一项不合要求就跳到下一轮
            Matcher cmp=COMPARE.matcher(test.get(test.size()-1).split(" = ",2)[1]); // 尝试提取比较方式和左右两个操作数
            if (cmp.matches() && types.containsKey(cmp.group(2)) && types.containsKey(cmp.group(3))) continue; // 如果匹配到整数比较且 types 中有左操作数且 types 中有右操作数，就跳过这一项
            for (BasicBlock b:blocks.values()) for (String line:b.lines) { // 逐块逐行检查函数里的指令
                if (b==head && !line.contains(" = phi ")) continue; // 如果 b 等于 head 且 line 中没有 “= phi”，就跳过这一项
                Matcher m=REGISTER.matcher(line); // 准备找出这段文字里所有以 % 开头的名字
                while (m.find()) if (temps.contains(m.group())) safe=false; // 在这条指令里继续查找寄存器名
            } // 对 line 的处理结束，继续看下一项
            if (!safe) continue; // 如果还不能保证安全，就跳过这一项
            Map<String,String> live=new LinkedHashMap<>(), carried=new LinkedHashMap<>(); // 分别记录仍然需要的值、跨轮传递的值
            for (String name:types.keySet()) live.put(name,ir.fresh()); // 依次检查变量类型中登记的名字，记下仍然需要的值，按 name 查找
            List<String> header=new ArrayList<>(), exit=new ArrayList<>(); // 分别记录头部内容、退出时的值
            for (String name:types.keySet()) { // 依次检查变量类型中登记的名字
                String end=renameValues(next.get(name),live); // 按新旧名字对照表改写当前用到的名字
                carried.put(name,end); // 记下跨轮传递的值，按 name 查找
                String phi=" = phi "+types.get(name)+" [ "+init.get(name)+", %"+before.name+" ], [ " // 拼接各条路径传来的值和对应的来源标签
                        +end+", %"+body.name+" ]"; // 从循环体回来时，phi 接收这一轮算出的结束值
                header.add(live.get(name)+phi); // 收集头部内容，留给后面统一处理
                exit.add(name+phi); // 把 name+phi 加入 exit
            } // 对 name 的处理结束，继续看下一项
            for (String line:body.lines.subList(0,body.lines.size()-1)) header.add(renameValues(line,live)); // 逐行检查计算部分，最后一条跳转单独处理，复制这条指令，同时换成当前路径的新名字
            before.lines.remove(before.lines.size()-1); // 移除 before 的旧终结指令，为新跳转留位置
            for (String t:temps) init.put(t,ir.fresh()); // 从临时变量中逐个取出 t，把 t 对应的值更新为新的临时名
            for (String line:test) { // 从测试结果中逐个取出 line
                before.lines.add(renameValues(line,init)); // 复制这条指令，同时换成当前路径的新名字
                header.add(renameValues(line,carried)); // 复制这条指令，同时换成当前路径的新名字
            } // 对 line 的处理结束，继续看下一项
            String targets=", label %"+body.name+", label %"+head.name; // 把各部分拼成 targets 所需的文本
            before.lines.add("br i1 "+init.get(branch.group(1))+targets); // 按条件把控制流接到真、假两个目标
            header.add("br i1 "+branch.group(1)+targets); // 按条件把控制流接到真、假两个目标
            exit.add("br label %"+branch.group(3)); // 无条件跳到 branch.group 块
            body.lines=header; // 把整理后的指令写回 body 块
            head.lines=exit; // 把整理后的指令写回 head 块
            placeBody(blocks,head,body); // 在输出顺序中把循环体放到循环头之前
        } // 对 head 的处理结束，继续看下一项
    } // rotateLoops 处理完毕

} // LoopRotation 的定义到这里结束

final class GuardedScan { // 加速有显式边界或乘积条件的扫描
    private static final Pattern ARRAY=Pattern.compile("(%\\w+) = getelementptr \\[(\\d+) x i32\\], ptr (\\S+), i32 0, i32 (\\S+)"); // 定义正则，后面用来识别数组定义或地址
    private final Optimizer ir; // 保存共享的优化器，生成临时名和调用其他优化时用它
    private final Set<String> primitives=new LinkedHashSet<>(); // 用集合记录基本运算
    final SentinelScan sentinel; // 保存专门处理遇到特定值就停的数组扫描器
    GuardedScan(Optimizer generator,String[] module) { // 保存上下文和识别扫描所需的辅助对象
        ir=generator; // 把 generator 作为当前的 ir
        sentinel=new SentinelScan(generator,primitives,module); // 为由元素值决定退出的循环生成批量查找
    } // 构造完成，后面可以使用这个对象

    String definitions() { return String.join("",primitives); } // 汇总扫描用的辅助定义，供模块末尾追加
    private BasicBlock block() { return new BasicBlock("p6scan"+ir.fresh().substring(1)); } // 创建新的扫描基本块
    private String op(BasicBlock b,String rhs) { return ir.emit(b.lines,rhs); } // 发出指令并返回临时结果名

    private boolean advanceProduct(Map<String,BasicBlock> blocks,BasicBlock head) { // 用一批末端的乘积条件判断能否整体推进
        if (head.predecessors.size()!=2 || head.lines.size()!=4 || !head.lines.get(0).contains(" = phi i32 ")) return false; // 检查块的前驱和跳转关系，有一项不合要求就放弃这次改写
        String phi=head.lines.get(0), index=phi.split(" = ")[0]; // 从循环头第一条 phi 中找出下标名
        String[] product=head.lines.get(1).split(" = ",2), compare=head.lines.get(2).split(" = ",2); // 拆开乘法和比较，检查是否在用下标的平方判断终点
        if (product.length!=2 || compare.length!=2) return false; // 如果 product.length 不等于 2 或 compare.length 不等于 2，就放弃这次改写
        Matcher mul=BINARY.matcher(product[1]), cmp=COMPARE.matcher(compare[1]), link=COND.matcher(terminator(head)); // 分别匹配整数二元运算和整数比较和条件跳转
        if (!mul.matches() || !cmp.matches() || !link.matches() || !link.group(1).equals(compare[0]) // 检查整数二元运算、整数比较、条件跳转的格式和操作数
                || link.group(2).equals(link.group(3)) || !mul.group(1).equals("mul")) return false; // 未满足 advanceProduct 的要求，交回调用者处理
        boolean lhs=product[0].equals(cmp.group(2)); // 记下 product[0]和左操作数是否相同
        if (!lhs && !product[0].equals(cmp.group(3))) return false; // 如果标记 lhs 为假且 product[0] 与右操作数不同，就放弃这次改写
        String bound=cmp.group(lhs?3:2); // 从匹配结果中取出 cmp 匹配的内容
        if (bound.equals(index) || bound.equals(product[0]) || bound.equals("undef") // 检查边界是否足够明确
                || !cmp.group(1).startsWith(lhs?"sl":"sg")) return false; // 未满足 advanceProduct 的要求，交回调用者处理
        String pred=cmp.group(1).endsWith("e")?"sle":"slt"; // cmp.group(1) 以“e”结尾时取 “sle”，否则取 “slt”
        boolean left=index.equals(mul.group(2)); // 记下 index 和左操作数是否相同
        if (!left && !index.equals(mul.group(3))) return false; // 如果左侧不符合条件且 index 与右操作数不同，就放弃这次改写
        String factor=mul.group(left?3:2); // 从匹配结果中取出 mul 匹配的内容
        boolean square=factor.equals(index); // 记下 factor 和 index 是否相同
        Integer k=constant(factor); // 检查 factor 能否直接读成整数常量
        if (!square && (k==null || k<=0)) return false; // 如果标记 square 为假且 k 还没确定或 k 不超过 0，就放弃这次改写
        int max=square?46340:Integer.MAX_VALUE/k; // 标记 square 为真时取 46340，否则取整数上限/k
        BasicBlock body=blocks.get(link.group(2)); // 找到条件成立时会进入的块
        if (body==head || body.lines.size()!=2 || body.predecessors.size()!=1 || !head.predecessors.contains(body) // 检查块的前驱和跳转关系
                || !terminator(body).equals("br label %"+head.name)) return false; // 未满足 advanceProduct 的要求，交回调用者处理
        BasicBlock before=head.predecessors.get(head.predecessors.get(0)==body?1:0); // 取出对应的前驱，检查从哪里进入当前块
        if (before==head || !terminator(before).equals("br label %"+head.name)) return false; // 检查块末跳转是否符合预期，有一项不合要求就放弃这次改写
        String seed=edgeValue(phi,before.name), update=edgeValue(phi,body.name); // 从入口取初值，从回边取更新后的下标
        if (seed==null || seed.equals("undef") || update==null || !body.lines.get(0).startsWith(update+" = ")) return false; // 检查所需信息是否齐全，有一项不合要求就放弃这次改写
        Matcher inc=BINARY.matcher(body.lines.get(0).substring(update.length()+3)); // 按整数二元运算的格式匹配，提取运算符和左右两项
        if (!inc.matches() || !inc.group(1).equals("add") || !inc.group(2).equals(index)) return false; // 如果没有匹配到整数二元运算或操作不是 add 或左操作数与 index 不同，就放弃这次改写
        Integer step=constant(inc.group(3)); // 检查右操作数能否直接读成整数常量
        if (step==null || step<=0 || step>128 || max<31*step) return false; // 检查步长和循环方向，有一项不合要求就放弃这次改写
        BasicBlock group=block(); // 创建新块，专门处理 group 这条路径
        String next=ir.fresh(); // 分配一个新的 %p6opt 名字，避免和原有结果冲突
        String iv=op(group,"phi i32 [ "+seed+", %"+before.name+" ], [ "+next+", %"+group.name+" ]"); // 从初值或上一批的末值开始本轮
        String guarded=op(group,"icmp ule i32 "+iv+", "+Math.min(max-31*step,Integer.MAX_VALUE-32*step)); // 按无符号数判断左边是否小于等于右边
        String last=op(group,"add i32 "+iv+", "+(31*step)); // 把两项加起来，结果记作 last
        String value=op(group,"mul i32 "+last+", "+(square?last:factor)); // 把两项相乘，结果记作 value
        String pass=op(group,"icmp "+pred+" i32 "+value+", "+bound); // 按原来的比较方式生成新的判断结果
        String ok=op(group,"and i1 "+guarded+", "+pass); // 所有条件都成立才通过
        group.lines.add(next+" = add i32 "+iv+", "+(32*step)); // 把两项加起来
        group.lines.add("br i1 "+ok+", label %"+group.name+", label %"+head.name); // 条件为真就去 group，否则去 head
        before.lines.set(before.lines.size()-1,"br label %"+group.name); // 让当前块直接跳到 group
        head.lines.set(0,phi.replace("[ "+seed+", %"+before.name+" ]","[ "+iv+", %"+group.name+" ]")); // 把改写后的内容放回循环头的指令的对应位置
        blocks.put(group.name,group); // 把 group 按标签加入块表
        return true; // 告诉调用者这次尝试成功了
    } // advanceProduct 处理完毕

    private boolean fixed(Map<String,BasicBlock> blocks,BasicBlock head,BasicBlock test, // 在边界已知时为固定区间构造快速扫描
                          BasicBlock body,String end,String index,String first,String rule,String last, // 传入循环体、出口、下标初值和决定何时停止的规则
                          String address,String other,int length,String predicate,boolean left,String bound) { // 指定要比较的地址、数组长度和比较方向
        Integer start=constant(first), limit=constant(last); // 分别尝试把这几个操作数解析成常量，不能确定时保留 null
        if (start==null || limit==null || blocks.get(end).lines.get(0).contains(" = phi ")) return false; // 起点和终点要确定，出口开头也不能带需要修补的 phi
        boolean reverse=rule.startsWith("sg"); // 比较符为 sgt 或 sge 时，按下标递减的顺序处理
        long count=(reverse?(long)start-limit:(long)limit-start)+(rule.endsWith("e")?1:0); // 把各部分拼成次数
        long base=reverse?start-count+1:start; // 按倒序处理时取 start-count+1，否则取 start
        if (count<8 || count>64 || base<0 || base+count>length) return false; // 检查长度和下标是否合法，有一项不合要求就返回假
        int bits=count<=32?32:64; // count 不超过 32 时取 32，否则取 64
        String ty="i"+bits; // 把各部分拼成 ty 所需的文本
        String guard=head.lines.get(1),success=null; // 保存原来的边界判断，再留出位置合并各组比较结果
        head.lines=new ArrayList<>(); // 把整理后的指令写回 head 块
        Map<Integer,String> splats=new HashMap<>(); // 建表记录复制到向量各路的标量值
        for (int pos=0;pos<count;) { // 从第一个位置起分组比较，最后一组根据剩余长度安排
            int w=Math.min(16,Math.max(4,Integer.highestOneBit((int)count-pos))); // 取较小值，结果记作 w
            int offset=Math.min(pos,(int)count-w); // 取较小值，确定偏移量
            String vec="<"+w+" x i32>"; // 把各部分拼成 vec 所需的文本
            String p=op(head,address+(base+offset)); // 按选定的运算生成一条 IR，把结果名存入 p
            String a=op(head,"load "+vec+", ptr "+p+", align 4"); // 从 p 指向的位置读出保存的值
            a=op(head,"freeze "+vec+" "+a); // 固定本次使用的值，保证多次引用结果一致
            String b=splats.get(w); // 查找复制到向量各路的标量值，用 w 定位
            if (other!=null) { // 这里处理 other 已经有值的情况
                String q=op(head,other+(base+offset)); // 按选定的运算生成一条 IR，把结果名存入 q
                b=op(head,"load "+vec+", ptr "+q+", align 4"); // 从 q 指向的位置读出保存的值
                b=op(head,"freeze "+vec+" "+b); // 固定本次使用的值，保证多次引用结果一致
            } else if (b==null) { // 这里处理 b 还没确定的情况
                String seed=op(head,"insertelement "+vec+" poison, i32 "+bound+", i32 0"); // 把标量放入向量的指定位置
                b=op(head,"shufflevector "+vec+" "+seed+", "+vec+" poison, "+vec+" zeroinitializer"); // 重排向量各路，准备配对计算
                splats.put(w,b); // 记下复制到向量各路的标量值，按 w 查找
            } // 这个分支到这里结束
            String match=op(head,"icmp "+predicate+" "+vec+" "+(left?a:b)+", "+(left?b:a)); // 按原来的比较方式生成新的判断结果
            String mask=op(head,"bitcast <"+w+" x i1> "+match+" to i"+w); // 保留位模式，换一种类型解释
            String word=op(head,"zext i"+w+" "+mask+" to "+ty); // 高位补零，将值扩到更宽的类型
            int shift=offset+(reverse?bits-(int)count:0); // 根据前面的值计算移位量
            if (shift>0) word=op(head,"shl "+ty+" "+word+", "+shift); // 若 shift 大于 0，就左移，相当于乘以对应的 2 的幂
            success=success==null?word:op(head,"or "+ty+" "+success+", "+word); // 根据条件决定是否用按位或合并位标记
            pos+=w; // 累加到 pos
        } // 本轮处理完，更新 pos 再检查循环条件
        String misses=op(head,"xor "+ty+" "+success+", -1"); // 用异或找出不同的位，结果记作 misses
        String f="@llvm."+(reverse?"ctlz":"cttz")+"."+ty; // 把各部分拼成 f 所需的文本
        primitives.add("declare "+ty+" "+f+"("+ty+", i1 immarg)\n"); // 收集基本运算，留给后面统一处理
        String n=op(head,"call "+ty+" "+f+"("+ty+" "+misses+", i1 false)"); // 在新 IR 中调用 ty
        if (bits>32) n=op(head,"trunc "+ty+" "+n+" to i32"); // 若 bits 大于 32，就截去高位，只保留目标类型容得下的低位
        head.lines.add(index+" = "+(reverse?"sub":"add")+" i32 "+first+", "+n); // 用 first 减去 n
        head.lines.add(guard); // 向 head 块追加 guard
        head.lines.add("br label %"+end); // 无条件跳到 end 块
        blocks.remove(test.name); // 从块表移除已被替代的测试结果的标签
        blocks.remove(body.name); // 从块表移除已被替代的循环体的标签
        return true; // 告诉调用者这次尝试成功了
    } // fixed 处理完毕

    boolean run(Map<String,BasicBlock> blocks,BasicBlock head) { // 匹配保护条件、加载和停止测试，组织扫描
        if (advanceProduct(blocks,head)) return true; // 如果 advanceProduct 的检查通过，就返回真
        if (head.predecessors.size()!=2 || head.lines.size()!=3 || !head.lines.get(0).contains(" = phi i32 ")) return false; // 检查块的前驱和跳转关系，有一项不合要求就放弃这次改写
        Matcher link=COND.matcher(terminator(head)); // 尝试提取分支条件以及真、假两个去向
        if (!link.matches() || !head.lines.get(1).startsWith(link.group(1)+" = ")) return false; // 检查条件跳转的格式和操作数，有一项不合要求就放弃这次改写
        String phi=head.lines.get(0), index=phi.split(" = ")[0]; // 找到控制扫描位置的 phi 以及它定义的下标名
        Matcher range=COMPARE.matcher(head.lines.get(1).split(" = ")[1]); // 尝试提取比较方式和左右两个操作数
        if (!range.matches() || !range.group(2).equals(index) || range.group(3).equals(index)) return false; // 如果没有匹配到整数比较或左操作数与 index 不同或右操作数与 index 相同，就放弃这次改写
        String pred=range.group(1); // 从匹配结果中取出比较方式
        if (!pred.startsWith("s")) return false; // 如果 pred 不以“s”开头，就放弃这次改写
        boolean reverse=pred.startsWith("sg"); // 大于或大于等于边界时继续，按反向扫描处理
        int step=reverse?-1:1; // 按倒序处理时取 -1，否则取 1

        BasicBlock test=blocks.get(link.group(2)); // 找到条件成立时会进入的块
        boolean pair=test.lines.size()==6; // 判断测试结果的指令正好有 6 条
        if (test==head || test.predecessors.size()!=1 || (!pair && test.lines.size()!=4)) return false; // 检查块的前驱和跳转关系，有一项不合要求就放弃这次改写
        Matcher cond=COND.matcher(terminator(test)), addr=ARRAY.matcher(test.lines.get(0)), load=READ32.matcher(test.lines.get(1)); // 分别匹配条件跳转和数组定义或地址和整数读取
        if (!cond.matches() || !cond.group(3).equals(link.group(3)) || !addr.matches() || !load.matches() // 检查条件跳转、数组定义或地址、整数读取的格式和操作数
                || !addr.group(4).equals(index) || !addr.group(1).equals(load.group(2))) return false; // 未满足 run 的要求，交回调用者处理
        String base=addr.group(3); // 取第 3 组内容作为基址
        String allocation=base+" = alloca ["+addr.group(2)+" x i32]"; // 把结果名和右侧计算拼成一条新的 IR 指令
        if (!base.startsWith("@global.") && !blocks.get("entry").lines.contains(allocation)) return false; // 如果不是全局数组，必须能在入口找到对应的数组分配
        Integer length=constant(addr.group(2)); // 检查 addr 匹配出的第 2 项能否直接读成整数常量
        String compare=test.lines.get(test.lines.size()-2); // 取倒数第二行，也就是末尾跳转之前的指令
        if (length==null || length<8 || !compare.startsWith(cond.group(1)+" = ")) return false; // 检查长度和下标是否合法，有一项不合要求就放弃这次改写
        Matcher cmp=COMPARE.matcher(compare.split(" = ")[1]); // 尝试提取比较方式和左右两个操作数
        if (!cmp.matches()) return false; // 如果没有匹配到整数比较，就放弃这次改写
        boolean left=cmp.group(2).equals(load.group(1)); // 记下左操作数和读出的结果名是否相同
        if (!left && !cmp.group(3).equals(load.group(1))) return false; // 如果左侧不符合条件且右操作数与读出的结果名不同，就放弃这次改写
        String bound=cmp.group(left?3:2); // 从匹配结果中取出 cmp 匹配的内容
        if (bound.equals(index) || bound.equals(load.group(1)) || bound.equals("undef")) return false; // 检查边界是否足够明确，有一项不合要求就放弃这次改写
        String other=null; // 先用 null 表示 other 还没确定
        if (pair) { // 这里处理标记 pair 为真的情况
            Matcher second=ARRAY.matcher(test.lines.get(2)), read=READ32.matcher(test.lines.get(3)); // 分别匹配数组定义或地址和整数读取
            if (!second.matches() || !read.matches() || !index.equals(second.group(4)) // 检查数组定义或地址、整数读取的格式和操作数
                    || !read.group(1).equals(bound) || !read.group(2).equals(second.group(1))) return false; // 未满足 run 的要求，交回调用者处理
            String ptr=second.group(3); // 取第 3 组内容作为指针
            String shape="["+second.group(2)+" x i32]"; // 把各部分拼成 shape 所需的文本
            if (!ptr.startsWith("@global.") && !blocks.get("entry").lines.contains(ptr+" = alloca "+shape)) return false; // 检查是否涉及额外的内存分配，满足条件时放弃这次改写
            Integer capacity=constant(second.group(2)); // 检查这个操作数能否直接读成整数常量
            if (capacity==null || capacity<8) return false; // 如果 capacity 还没确定或 capacity 小于 8，就放弃这次改写
            length=Math.min(length,capacity); // 取较小值，确定长度
            other="getelementptr "+shape+", ptr "+ptr+", i32 0, i32 "; // 拼好寻址指令，后面再补上具体下标
        } // 对 pair 成立时的处理到这里结束

        BasicBlock body=blocks.get(cond.group(2)); // 找到条件成立时会进入的块
        if (!head.predecessors.contains(body) || body.predecessors.size()!=1 || body.lines.size()>7 // 检查块的前驱和跳转关系
                || !terminator(body).equals("br label %"+head.name)) return false; // 未满足 run 的要求，交回调用者处理
        BasicBlock before=head.predecessors.get(head.predecessors.get(0)==body?1:0); // 取出对应的前驱，检查从哪里进入当前块
        if (before==head || !terminator(before).equals("br label %"+head.name)) return false; // 检查块末跳转是否符合预期，有一项不合要求就放弃这次改写
        String first=edgeValue(phi,before.name), next=edgeValue(phi,body.name); // 取出首次访问的下标和之后每一轮更新的下标
        if (first==null || next==null) return false; // 如果 first 还没确定或 next 还没确定时，放弃这次改写
        Map<String,Long> offsets=new HashMap<>(); // 建表记录相对起点的偏移
        offsets.put(index,0L); // 记下相对起点的偏移，按 index 查找
        String dest=null; // 暂时还没有找到目标
        Long distance=null; // 暂时还没有找到间距
        boolean store=false; // 把 store 标为假
        for (String s:body.lines.subList(0,body.lines.size()-1)) { // 逐行检查计算部分，最后一条跳转单独处理
            Matcher target=ARRAY.matcher(s), write=WRITE32.matcher(s); // 分别匹配数组定义或地址和整数写入
            if (target.matches()) { // 匹配到数组定义或地址时进入这个分支
                if (dest!=null || !target.group(2).equals(addr.group(2)) || !target.group(3).equals(base)) return false; // 检查所需信息是否齐全，有一项不合要求就放弃这次改写
                dest=target.group(1); // 取第 1 组内容作为目标
                distance=offsets.get(target.group(4)); // 从相对起点的偏移里取出下标 target 匹配出的第 4 项处的内容
                if (distance==null || distance*step>0) return false; // 如果 distance 还没确定或 distance*step 大于 0，就放弃这次改写
            } else if (write.matches()) { // 匹配到整数写入，接着检查它的操作数
                if (store || !write.group(2).equals(dest) || !write.group(1).equals(load.group(1))) return false; // 如果标记 store 为真或目标地址与 dest 不同或写入值与读出的结果名不同，就放弃这次改写
                store=true; // 把 store 标为真
            } else { // 其余指令只允许用常量加减下标来计算偏移
                int eq=s.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
                if (eq<0) return false; // 如果这行没有定义新值，就放弃这次改写
                Matcher m=BINARY.matcher(s.substring(eq+3)); // 按整数二元运算的格式匹配，提取运算符和左右两项
                if (!m.matches() || !m.group(2).equals(index)) return false; // 如果没有匹配到整数二元运算或左操作数与 index 不同，就放弃这次改写
                Integer n=constant(m.group(3)); // 检查右操作数能否直接读成整数常量
                if (n==null || !(m.group(1).equals("add") || m.group(1).equals("sub"))) return false; // 如果 n 还没确定或不满足“操作是 add 或操作是 sub”，就放弃这次改写
                offsets.put(s.substring(0,eq),m.group(1).equals("add")?n.longValue():-n.longValue()); // 记下相对起点的偏移
            } // 这一类指令的匹配处理完成
        } // 对 s 的处理结束，继续看下一项
        if (offsets.getOrDefault(next,0L)!=step) return false; // 检查步长和循环方向，满足条件时放弃这次改写
        if (!store && fixed(blocks,head,test,body,link.group(3),index,first,pred,range.group(3), // 如果标记 store 为假且 fixed 的检查通过，就返回真
                "getelementptr ["+addr.group(2)+" x i32], ptr "+base+", i32 0, i32 ", // 拼出从数组基址定位到某个元素的地址计算式
                other,length,cmp.group(1),left,bound)) return true; // 告诉调用者这次尝试成功了
        if (length<16) return false; // 如果 length 小于 16，就放弃这次改写
        if (store && (pair || length<128)) return false; // 如果标记 store 为真且标记 pair 为真或 length 小于 128，就放弃这次改写
        int width=!store && length>=2048?32:16; // 标记 store 为假且 length 至少为 2048 时取 32，否则取 16
        String vector="<"+width+" x i32>", mask="<"+width+" x i1>"; // 每个整数对应一个真假位，方便后面一次检查整组
        long delta=store?distance:0; // 标记 store 为真时取 distance，否则取 0
        long lo=reverse?width-1:-delta, hi=reverse?length-1-delta:length-width; // 根据方向和偏移，推算整组访问都不会越界的起点范围
        Integer limit=constant(range.group(3)); // 检查右操作数能否直接读成整数常量
        if (limit!=null) { // 这里处理 limit 已经有值的情况
            long distanceToLast=width-(pred.endsWith("e")?1L:0L); // 包含终点时，最后一项只需离起点组宽减一那么远
            if (reverse) lo=Math.max(lo,limit+distanceToLast); // 若按倒序处理，就取较大值，确定下界
            else hi=Math.min(hi,limit-distanceToLast); // 取较小值，确定上界
        } // 这个分支到这里结束
        if (hi<lo) return false; // 如果 hi 小于 lo，就放弃这次改写

        BasicBlock check=block(), probe=block(), commit=block(); // 分三个块完成边界检查、整组试读和确认结果
        String iv=ir.fresh(), advance=ir.fresh(); // 分别给本组起点和下一组起点取名
        before.lines.remove(before.lines.size()-1); // 移除 before 的旧终结指令，为新跳转留位置
        String operand=null; // 先用 null 表示 operand 还没确定
        if (!pair) { // 这里处理标记 pair 为假的情况
            String seed=op(before,"insertelement "+vector+" poison, i32 "+bound+", i32 0"); // 把标量放入向量的指定位置
            operand=op(before,"shufflevector "+vector+" "+seed+", "+vector+" poison, "+vector+" zeroinitializer"); // 重排向量各路，准备配对计算
        } // 这个分支到这里结束
        before.lines.add("br label %"+check.name); // 让当前块直接跳到 check
        BasicBlock latch=store?commit:probe; // 标记 store 为真时取 commit，否则取 probe
        check.lines.add(iv+" = phi i32 [ "+first+", %"+before.name+" ], [ "+advance+", %"+latch.name+" ]"); // 把初次进入和回跳时的值合到一起
        String biased=op(check,"sub i32 "+iv+", "+lo); // 用 iv 减去 lo
        String inArray=op(check,"icmp ule i32 "+biased+", "+(hi-lo)); // 按无符号数判断左边是否小于等于右边
        String last=op(check,"add i32 "+iv+", "+(step*(width-1))); // 把两项加起来，结果记作 last
        String both=inArray; // 把 inArray 作为当前的 both
        if (limit==null) { // 这里处理 limit 还没确定的情况
            String valid=op(check,"icmp "+pred+" i32 "+last+", "+range.group(3)); // 按原来的比较方式生成新的判断结果
            both=op(check,"and i1 "+inArray+", "+valid); // 所有条件都成立才通过
        } // 这个分支到这里结束
        check.lines.add("br i1 "+both+", label %"+probe.name+", label %"+head.name); // 条件为真就去 probe，否则去 head
        String ptr=op(probe,"getelementptr ["+addr.group(2)+" x i32], ptr "+base+", i32 0, i32 "+(reverse?last:iv)); // 按元素类型和下标算地址，暂时不读写内存
        String data=op(probe,"load "+vector+", ptr "+ptr+", align 4"); // 从 ptr 指向的位置读出一组元素
        String frozen=op(probe,"freeze "+vector+" "+data); // 固定本次使用的值，保证多次引用结果一致
        if (pair) { // 这里处理标记 pair 为真的情况
            String target=op(probe,other+(reverse?last:iv)); // 按选定的运算生成一条 IR，把结果名存入 target
            String second=op(probe,"load "+vector+", ptr "+target+", align 4"); // 从 target 指向的位置读出一组元素
            operand=op(probe,"freeze "+vector+" "+second); // 固定本次使用的值，保证多次引用结果一致
        } // 对 pair 成立时的处理到这里结束
        String matches=op(probe,"icmp "+cmp.group(1)+" "+vector+" "+(left?frozen:operand)+", "+(left?operand:frozen)); // 按原来的比较方式生成新的判断结果
        String bits=op(probe,"bitcast "+mask+" "+matches+" to i"+width); // 保留位模式，换一种类型解释
        String ok=op(probe,"icmp eq i"+width+" "+bits+", -1"); // 检查两边是否相等
        String resume=iv, failed=probe.name; // 默认从本组开头恢复逐项执行，找到准确位置后再调整
        if (store) { // 这里处理标记 store 为真的情况
            probe.lines.add("br i1 "+ok+", label %"+commit.name+", label %"+head.name); // 条件为真就去 commit，否则去 head
            String p=op(commit,"getelementptr i32, ptr "+ptr+", i64 "+delta); // 按元素类型和下标算地址，暂时不读写内存
            commit.lines.add("store "+vector+" "+frozen+", ptr "+p+", align 4"); // 把一批元素写回目标地址
            commit.lines.add(advance+" = add i32 "+iv+", "+(step*width)); // 把两项加起来
            commit.lines.add("br label %"+check.name); // 让当前块直接跳到 check
        } else { // 只读时能直接找出本组第一个不满足条件的元素
            probe.lines.add(advance+" = add i32 "+iv+", "+(step*width)); // 把两项加起来
            probe.lines.add("br i1 "+ok+", label %"+check.name+", label %"+commit.name); // 条件为真就去 check，否则去 commit
            String f="@llvm."+(reverse?"ctlz":"cttz")+".i"+width; // 把各部分拼成 f 所需的文本
            primitives.add("declare i"+width+" "+f+"(i"+width+", i1 immarg)\n"); // 收集基本运算，留给后面统一处理
            String misses=op(commit,"xor i"+width+" "+bits+", -1"); // 用异或找出不同的位，结果记作 misses
            String skip=op(commit,"call i"+width+" "+f+"(i"+width+" "+misses+", i1 true)"); // 在新 IR 中调用 width
            if (width<32) skip=op(commit,"zext i"+width+" "+skip+" to i32"); // 若 width 小于 32，就高位补零，将值扩到更宽的类型
            resume=op(commit,(reverse?"sub":"add")+" i32 "+iv+", "+skip); // 用 iv 减去 skip
            failed=commit.name; // 取出 commit 的标签名
            commit.lines.add("br label %"+head.name); // 让当前块直接跳到 head
        } // 另一种情况也处理完毕
        head.lines.set(0,index+" = phi i32 [ "+iv+", %"+check.name+" ], [ "+resume+", %"+failed+" ], [ "+next+", %"+body.name+" ]"); // 为每条来边列出对应的值，运行时只取其中一个
        for (BasicBlock b:List.of(check,probe,commit)) blocks.put(b.name,b); // 逐个处理这几个新块，按名字登记到块表，把 b 按标签加入块表
        return true; // 告诉调用者这次尝试成功了
    } // run 处理完毕
} // GuardedScan 的定义到这里结束

final class SentinelScan { // 为由元素值决定退出的循环生成批量查找
    private static final Pattern NAME=Pattern.compile("@(\\w+)\\("); // 定义正则，后面用来识别函数名
    private static final Pattern ARRAY=Pattern.compile("(%\\w+) = getelementptr \\[(\\d+) x i32\\], ptr (\\S+), i32 0, i32 (\\S+)"); // 定义正则，后面用来识别数组定义或地址
    private static final Pattern OBJECT=Pattern.compile("([@%]\\S+) = (?:global|alloca) \\[(\\d+) x i32\\](?: zeroinitializer)?"); // 定义正则，后面用来识别全局或局部对象
    private static final Pattern CALL=Pattern.compile("%\\w+ = call \\S+ @(\\w+)\\((.*)\\)"); // 定义正则，后面用来识别函数调用
    private final Optimizer ir; // 保存共享的优化器，生成临时名和调用其他优化时用它
    private final Set<String> primitives; // 记录新用到的 LLVM 内置函数声明，重复用也只声明一次
    private final Map<String,Integer> storage=new HashMap<>(); // 建表记录可用存储空间
    private final Map<String,Map<String,Integer>> capacities=new HashMap<>(); // 建表记录对象可访问的容量
    private String current; // 记住当前函数名，查指针形参能访问多少元素时要用

    private static String name(String header) { // 从函数定义头提取函数名
        Matcher m=NAME.matcher(header); // 尝试匹配函数名
        return m.find()?m.group(1):""; // 匹配到函数名时取函数名，否则取空串
    } // name 处理完毕

    SentinelScan(Optimizer generator,Set<String> declarations,String[] module) { // 收集已知数组长度及调用点传入的对象信息
        ir=generator; // 把 generator 作为当前的 ir
        primitives=declarations; // 把 declarations 作为当前的 primitives
        String caller=""; // 从空串开始，后面逐步拼出 caller
        for (String line:module) { // 从 module 中逐个取出 line
            String s=line.trim(); // 去掉行首行尾的空白，便于匹配指令格式
            if (s.startsWith("define ")) caller=name(s); // 若 s 以“define”开头，就从函数定义头提取函数名
            Matcher obj=OBJECT.matcher(s); // 尝试匹配全局或局部对象
            if (obj.matches()) { // 匹配到全局或局部对象，接着检查它的操作数
                Integer n=constant(obj.group(2)); // 检查 obj 匹配出的第 2 项能否直接读成整数常量
                if (n!=null) storage.put(obj.group(1),n); // 若 n 已经有值，就记下可用存储空间，按 obj 匹配出的第 1 项查找
            } // 这一类指令的匹配处理完成
            if (!s.contains("ptr ") || !s.contains(" = call ")) continue; // 如果 s 中没有 “ptr”或 s 中没有 “= call”，就跳过这一项
            Matcher c=CALL.matcher(s); // 尝试匹配函数调用
            if (!c.matches()) continue; // 如果没有匹配到函数调用，就跳过这一项
            String callee=c.group(1); // 取第 1 组内容存入 callee
            String[] actuals=c.group(2).split(", "); // 把参数列表拆成单个参数
            for (int j=0;j<actuals.length;j++) { // 用下标 j 遍历 actuals 的各项
                if (!actuals[j].startsWith("ptr ")) continue; // 如果 actuals[j] 不以“ptr”开头，就跳过这一项
                String pointer=actuals[j].substring(4), slot="%arg"+j; // 配对调用点传入的实际指针和被调函数里的形参名
                if (caller.equals(callee) && pointer.equals(slot)) continue; // 递归调用原样传回同一个指针时，不会带来新的容量信息
                capacities.computeIfAbsent(callee,k->new HashMap<>()).merge(slot,storage.getOrDefault(pointer,0),Math::min); // 同一形参可能对应不同长度的数组，按所有调用里最短的长度估计
            } // 本轮处理完，更新 j 再检查循环条件
        } // 对 line 的处理结束，继续看下一项
    } // 构造完成，后面可以使用这个对象

    void enter(String header) { current=name(header); } // 切换到当前函数的参数上下文

    int capacity(String base) { // 按局部数组、全局对象或形参查询容量
        return base.startsWith("%arg")?capacities.getOrDefault(current,Map.of()).getOrDefault(base,0) // 按“base 以“%arg”开头”的判断结果选择结果的取值
                :storage.getOrDefault(base,0); // 否则查数组登记过的容量，查不到就按未知处理
    } // capacity 处理完毕

    private BasicBlock block() { return new BasicBlock("p6find"+ir.fresh().substring(1)); } // 创建具有唯一名称的查找块
    private String op(BasicBlock b,String rhs) { return ir.emit(b.lines,rhs); } // 向指定块写入一条计算指令
    private static String edge(String value,BasicBlock from) { return "[ "+value+", %"+from.name+" ]"; } // 为 phi 生成一组输入值与前驱标签
    private static void branch(BasicBlock b,String flag,BasicBlock yes,BasicBlock no) { // 发出取决于比较结果的双向跳转
        b.lines.add("br i1 "+flag+", label %"+yes.name+", label %"+no.name); // 条件为真就去 yes，否则去 no
    } // branch 处理完毕

    boolean run(Map<String,BasicBlock> blocks,BasicBlock head,CompactStorage compact,Map<String,Span> bounds) { // 一批里有多个停止位置时，必须选原来扫描方向上最先遇到的那个
        if (head.predecessors.size()!=2 || head.lines.size()!=5 || !head.lines.get(0).contains(" = phi i32 ")) return false; // 检查块的前驱和跳转关系，有一项不合要求就放弃这次改写
        String phi=head.lines.get(0), index=phi.split(" = ")[0]; // 从头部 phi 中取出控制扫描的下标
        Matcher addr=ARRAY.matcher(head.lines.get(1)), load=READ32.matcher(head.lines.get(2)), branch=COND.matcher(terminator(head)); // 分别匹配数组定义或地址和整数读取和条件跳转
        if (!addr.matches() || !load.matches() || !branch.matches() // 检查数组定义或地址、整数读取、条件跳转的格式和操作数
                || !index.equals(addr.group(4)) || !addr.group(1).equals(load.group(2)) // 要求地址由这个下标算出，读取的也确实是这个地址
                || !head.lines.get(3).startsWith(branch.group(1)+" = ")) return false; // 未满足 run 的要求，交回调用者处理
        Matcher cmp=COMPARE.matcher(head.lines.get(3).split(" = ")[1]); // 尝试提取比较方式和左右两个操作数
        if (!cmp.matches()) return false; // 如果没有匹配到整数比较，就放弃这次改写
        boolean left=load.group(1).equals(cmp.group(2)); // 记下读出的结果名和左操作数是否相同
        if (!left && !load.group(1).equals(cmp.group(3))) return false; // 如果左侧不符合条件且读出的结果名与右操作数不同，就放弃这次改写
        String bound=cmp.group(left?3:2), pred=cmp.group(1); // 从匹配结果中分别取出 cmp 匹配的内容、比较方式
        if (bound.equals(index) || bound.equals(load.group(1)) || bound.equals("undef")) return false; // 检查边界是否足够明确，有一项不合要求就放弃这次改写
        String base=addr.group(3); // 取第 3 组内容作为基址
        int length=capacity(base); // 按局部数组、全局对象或形参查询容量
        if (length<32) return false; // 如果 length 小于 32，就放弃这次改写
        BasicBlock body=blocks.get(branch.group(2)), exit=blocks.get(branch.group(3)); // 条件成立时进入扫描体，不成立时离开循环
        if (body==exit || body==head || exit==head || body.lines.size()!=2 || body.predecessors.size()!=1 // 检查块的前驱和跳转关系
                || !head.predecessors.contains(body) || !terminator(body).equals("br label %"+head.name)) return false; // 未满足 run 的要求，交回调用者处理
        BasicBlock before=head.predecessors.get(head.predecessors.get(0)==body?1:0); // 取出对应的前驱，检查从哪里进入当前块
        if (before==head || !terminator(before).equals("br label %"+head.name)) return false; // 检查块末跳转是否符合预期，有一项不合要求就放弃这次改写
        String seed=edgeValue(phi,before.name), update=edgeValue(phi,body.name); // 读出第一次扫描的位置和之后每轮推进的位置
        if (seed==null || seed.equals("undef") || update==null || !body.lines.get(0).startsWith(update+" = ")) return false; // 检查所需信息是否齐全，有一项不合要求就放弃这次改写
        Matcher inc=BINARY.matcher(body.lines.get(0).substring(update.length()+3)); // 按整数二元运算的格式匹配，提取运算符和左右两项
        if (!inc.matches() || !inc.group(2).equals(index) || !inc.group(3).equals("1")) return false; // 如果没有匹配到整数二元运算或左操作数与 index 不同或右操作数与 1 不同，就放弃这次改写
        String step=inc.group(1); // 从匹配结果中取出运算符
        if (!step.equals("add") && !step.equals("sub")) return false; // 如果操作不是 add 且操作不是 sub，就放弃这次改写
        boolean reverse=step.equals("sub"); // 下标每次减一时，从后往前扫描
        boolean dynamic=bound.startsWith("%"); // 比较目标是一个变量，只有运行时才知道具体值
        Span valuesSeen=Span.get(bounds,load.group(1)), keyRange=Span.get(bounds,bound); // 分别查出数组元素和比较目标的可能范围
        long spread=valuesSeen.hi()-valuesSeen.lo(); // 用 valuesSeen 的上界减去 valuesSeen 的下界
        long variation=keyRange.hi()-keyRange.lo(); // 用 keyRange 的上界减去 keyRange 的下界
        boolean ordered=pred.startsWith("s"); // 以 s 开头的是带符号的大小比较，区别于相等或不等
        boolean less=pred.startsWith("sl")==left; // 考虑数组元素放在比较哪边，统一判断是否在比较小于
        long gap=less?valuesSeen.hi()-keyRange.lo():keyRange.hi()-valuesSeen.lo(); // 按“标记 less 为真”的判断结果选择 gap 的取值
        boolean stable=ordered && spread>0 && spread<65536 && 8*variation<spread; // 只有数值范围适中且阈值变化较小时，才用范围估算扫描长度
        boolean extended=stable && 8*gap<=spread; // 判断标记 stable 为真且 8*gap 不超过 spread
        boolean shortRun=stable && 8*(gap-variation)>=7*spread; // 按阈值和数组值的相对位置，估计是否很快就会停
        boolean prefer=extended || (length>=16384 && !shortRun); // 预计会扫很久，或者数组很大且不像短扫描时，优先考虑压缩存储
        CompactStorage.Element narrow=compact.scan(base,keyRange,prefer); // 为扫描循环选择允许的窄元素表示
        int w=dynamic?8:(length>=2048?32:16); // 按“需要在运行时才能确定”的判断结果选择 w 的取值
        if (narrow!=null) w=narrow.type().equals("i8")?32:16; // 若 narrow 已经有值，就 narrow.type() 与 “i8” 相同时取 32，否则取 16
        String vec="<"+w+" x i32>", mask="<"+w+" x i1>"; // 准备整数向量和对应的真假向量，每项比较得到一位
        String gep="getelementptr ["+addr.group(2)+" x i32], ptr "+base+", i32 0, i32 "; // 拼好寻址指令，后面再补上具体下标
        BasicBlock check=block(), batch=block(), found=block(), fallback=block(); // 分开安排越界检查、批量扫描、找到停止位置和逐项执行
        List<String> inputs=new ArrayList<>(), values=new ArrayList<>(); // 分别记录各个输入值、当前可用的值
        before.lines.remove(before.lines.size()-1); // 移除 before 的旧终结指令，为新跳转留位置
        String type="i32", lanes=vec, limit=bound, relation=pred; // 默认比较 32 位整数，能缩窄时再统一调整类型和比较方式
        if (narrow!=null) { // 这里处理 narrow 已经有值的情况
            type=narrow.type(); // 取出实际能容纳这些值的较小整数类型
            lanes="<"+w+" x "+type+">"; // 把各部分拼成 lanes 所需的文本
            if (dynamic) limit=op(before,"trunc i32 "+bound+" to "+type); // 若需要在运行时才能确定，就截去高位，只保留目标类型容得下的低位
            if (!narrow.signed() && pred.startsWith("s")) relation="u"+pred.substring(1); // 若 signed 返回假且 pred 以“s”开头，就把各部分拼成 relation 所需的文本
        } // 这个分支到这里结束
        BasicBlock splat=narrow==null?batch:before; // narrow 还没确定时取 batch，否则取 before
        String b=op(splat,"insertelement "+lanes+" poison, "+type+" "+limit+", i32 0"); // 把标量放入向量的指定位置
        b=op(splat,"shufflevector "+lanes+" "+b+", "+lanes+" poison, "+vec+" zeroinitializer"); // 重排向量各路，准备配对计算
        Span arrayValues=Span.get(bounds,load.group(1)),threshold=Span.get(bounds,bound); // 取数组元素范围和停止阈值范围，估算是否值得先看第一项
        long span=arrayValues.hi()-arrayValues.lo(); // 用 arrayValues 的上界减去 arrayValues 的下界
        boolean below=pred.equals("slt")==left; // 根据小于比较和操作数次序，判断元素要落在阈值哪侧
        long accepted=below?threshold.hi()-arrayValues.lo():arrayValues.hi()-threshold.lo(); // 按“标记 below 为真”的判断结果选择 accepted 的取值
        long distance=below?-threshold.hi():threshold.lo(); // 根据条件在 -threshold.hi() 和 threshold 的下界中选一个
        long width=threshold.hi()-threshold.lo(); // 计算这一批适合一起处理的元素数
        boolean likelyShort=!pred.equals("ne") && span<(1L<<31) // 排除不等比较和过宽的数值范围，再估计是否会很快停止
                && (8*accepted<span || (8*distance>span && 2*accepted<span && 4*width<span) // 满足继续条件的值很少，可能头几个元素就会触发停止
                  || (8*width<span && 10*distance>=span && 16*accepted<=9*span)); // 阈值变化很小时也结合它的位置和通过比例来估算
        if (dynamic && (pred.equals("slt") || pred.equals("sgt") || pred.equals("ne"))) { // 比较目标运行时才知道时，针对这几种比较先检查首项
            String p=op(before,gep+seed), x=op(before,"load i32, ptr "+p); // 先用起始下标定位数组元素，读出第一个数
            if (likelyShort) { // 这里处理标记 likelyShort 为真的情况
                String start=op(before,"icmp "+pred+" i32 "+(left?x:bound)+", "+(left?bound:x)); // 按原来的比较方式生成新的判断结果
                branch(before,start,check,head); // 生成条件跳转，把当前块接到两个可能的后继
            } else { // 其他情况下只先判断首项是否恰好等于目标值
                String same=op(before,"icmp eq i32 "+x+", "+bound); // 判断 x 是否等于 bound
                branch(before,same,head,check); // 生成条件跳转，把当前块接到两个可能的后继
            } // 另一种情况也处理完毕
            inputs.add(edge(seed,before)); // 把 edge(seed,before) 加入 inputs
            values.add(edge(x,before)); // 把 edge(x,before) 加入 values
        } else before.lines.add("br label %"+check.name); // 让当前块直接跳到 check

        String next=ir.fresh(); // 分配一个新的 %p6opt 名字，避免和原有结果冲突
        String live=op(check,"phi i32 "+edge(seed,before)+", "+edge(next,batch)); // 从到达这里的那条边取值，作为 live 的输入
        String first=reverse?op(check,"sub i32 "+live+", "+(w-1)):live; // 根据条件决定是否用左边的值减去右边的值
        String fits=op(check,"icmp ule i32 "+first+", "+(length-w)); // 按无符号数判断左边是否小于等于右边
        branch(check,fits,batch,fallback); // 生成条件跳转，把当前块接到两个可能的后继
        String p=op(batch,gep+first); // 按选定的运算生成一条 IR，把结果名存入 p
        String v=op(batch,"load "+vec+", ptr "+p+", align 4"); // 从 p 指向的位置读出保存的值
        if (narrow!=null) v=op(batch,"trunc "+vec+" "+v+" to "+lanes); // 若 narrow 已经有值，就截去高位，只保留目标类型容得下的低位
        v=op(batch,"freeze "+lanes+" "+v); // 固定本次使用的值，保证多次引用结果一致
        String ok=op(batch,"icmp "+relation+" "+lanes+" "+(left?v:b)+", "+(left?b:v)); // 按原来的比较方式生成新的判断结果
        String bits=op(batch,"bitcast "+mask+" "+ok+" to i"+w); // 保留位模式，换一种类型解释
        String all=op(batch,"icmp eq i"+w+" "+bits+", -1"); // 检查两边是否相等
        batch.lines.add(next+" = "+step+" i32 "+live+", "+w); // 把结果名和改写后的表达式拼成一条指令
        branch(batch,all,check,found); // 生成条件跳转，把当前块接到两个可能的后继
        String f="@llvm."+(reverse?"ctlz":"cttz")+".i"+w; // 把各部分拼成 f 所需的文本
        primitives.add("declare i"+w+" "+f+"(i"+w+", i1 immarg)\n"); // 收集基本运算，留给后面统一处理
        String misses=op(found,"xor i"+w+" "+bits+", -1"); // 用异或找出不同的位，结果记作 misses
        String count=op(found,"call i"+w+" "+f+"(i"+w+" "+misses+", i1 true)"); // 在新 IR 中调用 w
        if (w<32) count=op(found,"zext i"+w+" "+count+" to i32"); // 若 w 小于 32，就高位补零，将值扩到更宽的类型
        String result=op(found,step+" i32 "+live+", "+count); // 按选定的运算生成一条 IR，把结果名存入 result
        String at=op(found,gep+result); // 按选定的运算生成一条 IR，把结果名存入 at
        String read=op(found,"load i32, ptr "+at); // 从 at 指向的位置读出保存的值
        found.lines.add("br label %"+head.name); // 让当前块直接跳到 head
        inputs.add(edge(result,found)); // 收集各个输入值，留给后面统一处理
        values.add(edge(read,found)); // 把 edge(read,found) 加入 values

        String scalar=op(fallback,"phi i32 "+edge(live,check)+", "+edge(update,fallback)); // 从到达这里的那条边取值，作为 scalar 的输入
        String q=op(fallback,gep+scalar), x=op(fallback,"load i32, ptr "+q); // 回到逐项执行时，先取当前元素的地址，再读出它的值
        String cont=op(fallback,"icmp "+pred+" i32 "+(left?x:bound)+", "+(left?bound:x)); // 按原来的比较方式生成新的判断结果
        fallback.lines.add(update+" = "+step+" i32 "+scalar+", 1"); // 把结果名和改写后的表达式拼成一条指令
        branch(fallback,cont,fallback,head); // 生成条件跳转，把当前块接到两个可能的后继
        inputs.add(edge(scalar,fallback)); // 收集各个输入值，留给后面统一处理
        values.add(edge(x,fallback)); // 把 edge(x,fallback) 加入 values

        head.lines.set(0,index+" = phi i32 "+String.join(", ",inputs)); // 为每条来边列出对应的值，运行时只取其中一个
        head.lines.set(1,load.group(1)+" = phi i32 "+String.join(", ",values)); // 为每条来边列出对应的值，运行时只取其中一个
        head.lines.set(2,addr.group(1)+" = "+gep+index); // 把改写后的内容放回循环头的指令的对应位置
        head.lines.set(4,"br label %"+exit.name); // 让当前块直接跳到 exit
        blocks.remove(body.name); // 从块表移除已被替代的循环体的标签
        for (BasicBlock b0:blocks.values()) { // 按原顺序遍历基本块，把这几个新块插入扫描循环附近
            List<String> code=new ArrayList<>(); // 准备存放将要生成的指令
            for (String line:b0.lines) { // 逐行检查 b0 的指令
                Matcher write=WRITE32.matcher(line); // 尝试匹配整数写入
                if (write.matches() && addr.group(1).equals(write.group(2))) { // 匹配到整数写入且 addr 匹配出的第 1 项与目标地址相同时进入这个分支
                    String local=ir.emit(code,gep+index); // 按选定的运算生成一条 IR，把结果名存入 local
                    line="store i32 "+write.group(1)+", ptr "+local; // 把各部分拼成这条指令
                } // 这个分支到这里结束
                code.add(line); // 把这条指令原样加入新列表
            } // 对 line 的处理结束，继续看下一项
            b0.lines=code; // 把整理后的指令写回 b0 块
        } // 对 b0 的处理结束，继续看下一项
        if (exit.predecessors.size()==1 && exit!=before && !exit.lines.get(0).contains(" = phi ")) { // 检查块的前驱和跳转关系
            exit.lines.addAll(0,head.lines.subList(0,4)); // 把 0 接到 exit 块
            blocks.remove(head.name); // 从块表移除已被替代的循环头的标签
            for (BasicBlock b0:List.of(before,found,fallback)) // 逐个处理这几个候选项
                b0.lines.set(b0.lines.size()-1,renameValues(terminator(b0),Map.of("%"+head.name,"%"+exit.name))); // 修改原指令引用的名字，保持定义和使用一致
        } // 这个分支到这里结束
        for (BasicBlock b0:List.of(check,batch,found,fallback)) blocks.put(b0.name,b0); // 逐个处理这几个新块，按名字登记到块表，把 b0 按标签加入块表
        return true; // 告诉调用者这次尝试成功了
    } // run 处理完毕
} // SentinelScan 的定义到这里结束

final class DivisorVectors { // 并行试探多个候选除数并保留退出语义
    private static final int WIDTH=16; // 把 WIDTH 设为 16
    private static final String VECTOR="<"+WIDTH+" x i32>"; // 把各部分拼成 VECTOR 所需的文本
    private final Optimizer ir; // 保存共享的优化器，生成临时名和调用其他优化时用它
    private final StringBuilder globals=new StringBuilder(); // 准备拼接要输出的文本
    private int count; // 统计已经生成了多少套批量试除代码，限制代码体积
    DivisorVectors(Optimizer generator) { ir=generator; } // 接入优化上下文与指令生成器

    String definitions() { return globals.toString(); } // 返回试除路径需要追加的全局定义
    private String op(BasicBlock b,String rhs) { return ir.emit(b.lines,rhs); } // 发出有结果的运算
    private String rhs(String line) { return line.substring(line.indexOf(" = ")+3); } // 从指令中分离等号右侧的计算

    boolean attach(Map<String,BasicBlock> prefix, BasicBlock previous, BasicBlock head, BasicBlock stop, // 在已经单独处理的前几轮和原循环之间接入批量试除
                   String index,int start,int step,Set<String> locals, // 指定用作除数的下标、起点、步长和循环内定义的变量
                   List<String> check,List<String> body,boolean stopOnTrue) { // 分开传入继续条件和试除操作，标明判断为真时是否停止
        if (count>=4 || step<1 || step>64 || start<2 || start>32767 || check.size()>2 || check.isEmpty() // 检查步长和循环方向
                || body.size()!=2) return false; // 未满足 attach 的要求，交回调用者处理
        Matcher rem=BINARY.matcher(rhs(body.get(0))); // 按整数二元运算的格式匹配，提取运算符和左右两项
        Matcher eq=COMPARE.matcher(rhs(body.get(1))); // 尝试提取比较方式和左右两个操作数
        if (!rem.matches() || !rem.group(1).equals("srem") || !rem.group(3).equals(index) // 检查整数二元运算、整数比较的格式和操作数
                || locals.contains(rem.group(2)) || !eq.matches() || !body.get(0).startsWith(eq.group(2)+" = ") // 也要检查 locals 中有左操作数、没有匹配到整数比较
                || !eq.group(1).equals(stopOnTrue?"eq":"ne")) return false; // 未满足 attach 的要求，交回调用者处理
        Integer target=constant(eq.group(3)); // 检查右操作数能否直接读成整数常量
        if (target==null || target<0 || target>=start) return false; // 如果 target 还没确定或 target 小于 0 或 target 至少为 start，就放弃这次改写
        String test=check.get(check.size()-1); // 从 check 中查 check.size()-1 对应的值
        Matcher guard=COMPARE.matcher(rhs(test)); // 尝试提取比较方式和左右两个操作数
        if (!guard.matches() || !(guard.group(1).equals("slt") || guard.group(1).equals("sle")) // 检查整数比较的格式和操作数
                || locals.contains(guard.group(3)) || !terminator(head).startsWith("br i1 "+test.split(" = ")[0]+",")) return false; // 未满足 attach 的要求，交回调用者处理
        String limit=guard.group(3); // 从匹配结果中取出右操作数
        boolean square=check.size()==2; // 判断检查块的数量等于 2
        if (square && !check.get(0).equals(guard.group(2)+" = mul i32 "+index+", "+index)) return false; // 检查匹配到的操作数是否符合要求，满足条件时放弃这次改写
        if (!square && !guard.group(2).equals(index)) return false; // 如果标记 square 为假且左操作数与 index 不同，就放弃这次改写
        int chunks=0; // 把 chunks 设为 0
        Integer known=constant(limit); // 检查 limit 能否直接读成整数常量
        while (chunks<32) { // 只要 chunks 小于 32 就继续下一步
            long last=start+((long)(chunks+1)*WIDTH-1)*step; // 根据前面的值计算末项
            if (last>(square?46340:65535)) break; // 需要平方时先保证平方不会溢出，否则按另一种上限限制除数
            long bound=square?last*last:last; // 标记 square 为真时取 last*last，否则取 last
            if (known!=null && (guard.group(1).equals("slt")?bound>=known:bound>known)) break; // 检查边界是否足够明确，满足条件时停止这次查找
            chunks++; // 把 chunks 加一
        } // 重新检查循环条件，决定是否继续
        if (chunks==0) return false; // 如果 chunks 为零，就放弃这次改写
        int max=start+(chunks*WIDTH-1)*step; // 根据前面的值计算最大值
        String global="@p6.recip."+count++; // 把各部分拼成 global 所需的文本
        String type="["+chunks+" x "+VECTOR+"]"; // 把各部分拼成类型
        globals.append(global+" = private constant "+type+" [\n"); // 把这一段文本接到已有输出后面
        for (int j=0;j<chunks;j++) { // 循环变量 j 从 0 开始，j 小于 chunks 时继续
            List<String> lanes=new ArrayList<>(); // 准备存放每一路的值
            for (int k=0;k<WIDTH;k++) { // 循环变量 k 从 0 开始，k 小于 WIDTH 时继续
                long divisor=start+(j*WIDTH+k)*step; // 用 start 加上 (j*WIDTH+k)*step
                long reciprocal=((1L<<32)+divisor-1)/divisor; // 用当前值除以 divisor 取商
                lanes.add("i32 "+reciprocal); // 收集每一路的值，留给后面统一处理
            } // 本轮处理完，更新 k 再检查循环条件
            globals.append("  "+VECTOR+" <"+String.join(", ",lanes)+">"+(j+1==chunks?"\n":",\n")); // 把这一段文本接到已有输出后面
        } // 本轮处理完，更新 j 再检查循环条件
        globals.append("], align 16\n"); // 把这一段文本接到已有输出后面
        BasicBlock setup=new BasicBlock("p6divsetup"+count); // 新建保存 setup 路径指令的基本块
        BasicBlock enter=new BasicBlock("p6divcheck"+count); // 新建保存 enter 路径指令的基本块
        BasicBlock probe=new BasicBlock("p6divtest"+count); // 新建保存 probe 路径指令的基本块
        previous.lines.set(previous.lines.size()-1,renameValues(terminator(previous),Map.of("%"+head.name,"%"+setup.name))); // 修改原指令引用的名字，保持定义和使用一致
        String u=op(setup,"sub i32 "+rem.group(2)+", "+target); // 用左边的值减去右边的值，结果记作 u
        String safe=op(setup,"icmp ule i32 "+u+", "+(0xffffffffL/max)); // 按无符号数判断左边是否小于等于右边
        String first=op(setup,"insertelement "+VECTOR+" poison, i32 "+u+", i32 0"); // 把标量放入向量的指定位置
        String values=op(setup,"shufflevector "+VECTOR+" "+first+", "+VECTOR+" poison, "+VECTOR+" zeroinitializer"); // 重排向量各路，准备配对计算
        setup.lines.add("br i1 "+safe+", label %"+enter.name+", label %"+head.name); // 条件为真就去 enter，否则去 head
        String lane=ir.fresh(), div=ir.fresh(), next=ir.fresh(), nextDiv=ir.fresh(); // 给当前组位置、起始除数以及下一组对应的两个值取名
        enter.lines.add(lane+" = phi i32 [ 0, %"+setup.name+" ], [ "+next+", %"+probe.name+" ]"); // 为每条来边列出对应的值，运行时只取其中一个
        enter.lines.add(div+" = phi i32 [ "+start+", %"+setup.name+" ], [ "+nextDiv+", %"+probe.name+" ]"); // 为每条来边列出对应的值，运行时只取其中一个
        String end=op(enter,"add i32 "+div+", "+((WIDTH-1)*step)); // 把两项加起来，结果记作 end
        String boundary=square?op(enter,"mul i32 "+end+", "+end):end; // 根据条件决定是否让 end 乘以 end
        String range=op(enter,"icmp "+guard.group(1)+" i32 "+boundary+", "+limit); // 按原来的比较方式生成新的判断结果
        String valid=op(enter,"icmp ult i32 "+lane+", "+chunks); // 按无符号数判断 lane 是否小于 chunks
        String full=op(enter,"and i1 "+range+", "+valid); // 所有条件都成立才通过
        enter.lines.add("br i1 "+full+", label %"+probe.name+", label %"+head.name); // 条件为真就去 probe，否则去 head
        String ptr=op(probe,"getelementptr "+type+", ptr "+global+", i32 0, i32 "+lane); // 按元素类型和下标算地址，暂时不读写内存
        String factors=op(probe,"load "+VECTOR+", ptr "+ptr+", align 16"); // 从 ptr 指向的位置读出保存的值
        String products=op(probe,"mul "+VECTOR+" "+values+", "+factors); // 把两项相乘，结果记作 products
        String hits=op(probe,"icmp ult "+VECTOR+" "+products+", "+factors); // 按无符号数判断左边是否小于右边
        String bits=op(probe,"bitcast <"+WIDTH+" x i1> "+hits+" to i"+WIDTH); // 保留位模式，换一种类型解释
        String match=op(probe,"icmp ne i"+WIDTH+" "+bits+", 0"); // 检查两边是否不同
        probe.lines.add(next+" = add i32 "+lane+", 1"); // 计算 lane 加 1
        probe.lines.add(nextDiv+" = add i32 "+div+", "+(WIDTH*step)); // 把两项加起来
        probe.lines.add("br i1 "+match+", label %"+stop.name+", label %"+enter.name); // 条件为真就去 stop，否则去 enter
        String phi=head.lines.get(0); // 取出第一条指令，检查块头的合流值
        String from="[ "+start+", %"+previous.name+" ]"; // 把各部分拼成 from 所需的文本
        if (!phi.contains(from)) throw new IllegalStateException(); // 如果 phi 中没有 from，就报告这里无法继续处理
        head.lines.set(0,phi.replace(from,"[ "+start+", %"+setup.name+" ], [ "+div+", %"+enter.name+" ]")); // 把改写后的内容放回循环头的指令的对应位置
        for (BasicBlock block:List.of(setup,enter,probe)) prefix.put(block.name,block); // 逐个处理这几个候选项，记下前缀部分，按当前块的标签查找
        return true; // 告诉调用者这次尝试成功了
    } // attach 处理完毕
} // DivisorVectors 的定义到这里结束
