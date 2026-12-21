package impl; // 和其他优化类放在同一个包，方便共享类和方法

import java.util.*; // 引入存指令、查名字和去重用的集合
import java.util.regex.*; // 用正则从 IR 文本中提取操作数和标签
import static impl.IR.*; // 直接使用 IR 里的类型、指令匹配规则和图操作


final class WinnerReuse { // 上次的极值和下标仍有效时就沿用，失效时再更新候选或重扫
    private final Optimizer ir; // 保存共享的优化器，生成临时名和调用其他优化时用它
    WinnerReuse(Optimizer ir) { this.ir=ir; } // 连接循环和向量分析所需的上下文
    private static final Pattern FIXED=Pattern.compile("(%\\w+) = getelementptr (\\[\\d+ x i32\\]), ptr (%\\w+), i32 0, i32 (%\\w+)"); // 定义正则，后面用来识别固定位置的寻址

    private record Carry(BasicBlock outer,BasicBlock start,String value,String cell,String score,String array) {} // 记录外层块、候选值、单元及评分表达式

    private Carry tracked(Map<String,BasicBlock> blocks,Loop l,Winner w,BasicBlock exit) { // 识别外层循环传递的候选及受影响的单元
        BasicBlock pre=l.before(); // 取得第一次进入循环前的基本块
        if (pre.predecessors.size()!=1 || exit==null || exit.predecessors.size()!=1 // 检查块的前驱和跳转关系
                || exit.predecessors.get(0)!=l.head()) return null; // 没有找到合适的结果，交给调用者尝试其他办法
        BasicBlock outer=pre.predecessors.get(0),entry=blocks.get("entry"); // 找到包着本次扫描的外层循环，以及函数入口
        if (outer.predecessors.size()!=2 || !outer.predecessors.contains(exit) || entry==null // 检查块的前驱和跳转关系
                || !terminator(exit).equals("br label %"+outer.name)) return null; // 没有找到合适的结果，交给调用者尝试其他办法
        BasicBlock start=outer.predecessors.get(outer.predecessors.get(0)==exit?1:0); // 取出对应的前驱，检查从哪里进入当前块
        if (new HashSet<>(List.of(pre,l.head(),l.body(),exit,outer,start)).size()!=6) return null; // 检查循环头与相邻块的关系，满足条件时不再尝试，返回 null
        String cell=null,address=null,array=null,score=null; // 分开追踪读出的元素、它的地址、所在数组和比较用的分数
        for (String line:l.instructions()) { // 按原顺序检查循环体里的每条计算指令
            if (line.startsWith("store ") || line.contains("call ") || line.contains("alloca ") // 检查是否涉及额外的内存分配
                    || line.contains("undef") || line.contains("poison")) return null; // 没有找到合适的结果，交给调用者尝试其他办法
            Matcher ptr=FIXED.matcher(line),read=READ32.matcher(line); // 分别匹配固定位置的寻址和整数读取
            if (ptr.matches() && ptr.group(4).equals(l.index())) { // 匹配到固定位置的寻址且下标与循环下标相同时进入这个分支
                if (address!=null || !entry.lines.contains(ptr.group(3)+" = alloca "+ptr.group(2))) return null; // 检查是否涉及额外的内存分配，有一项不合要求就返回 null
                address=ptr.group(1); // 从匹配结果中取出结果指针
                array="getelementptr "+ptr.group(2)+", ptr "+ptr.group(3)+", i32 0, i32 "; // 拼好寻址指令，后面再补上具体下标
            } // 这个分支到这里结束
            if (read.matches()) { // 匹配到整数读取，接着检查它的操作数
                if (!read.group(2).equals(address) || cell!=null) return null; // 如果读取地址与 address 不同或 cell 已经有值，就返回 null
                cell=read.group(1); // 从匹配结果中取出读出的结果名
            } // 这一类指令的匹配处理完成
            if (line.startsWith(w.candidate()+" = ")) score=line.substring(w.candidate().length()+3); // 找出候选值怎么计算，更新数组后可能还要重算这个分数
        } // 对 line 的处理结束，继续看下一项
        if (cell==null || score==null) return null; // 如果 cell 还没确定或 score 还没确定时，返回 null
        if (w.candidate().equals(cell)) { // 这里处理 w.candidate() 与 cell 相同的情况
            if (l.instructions().size()!=6) return null; // 如果循环体内的指令数不等于 6，就返回 null
            score=null; // 先用 null 表示 score 还没确定
        } else { // 如果比较的不是原始元素，就多核对一步分数计算
            if (l.instructions().size()!=7) return null; // 如果循环体内的指令数不等于 7，就返回 null
            Matcher op=BINARY.matcher(score); // 按整数二元运算的格式匹配，提取运算符和左右两项
            if (!op.matches() || !(op.group(1).equals("add") || op.group(1).equals("sub"))) return null; // 如果没有匹配到整数二元运算或不满足“操作是 add 或操作是 sub”，就返回 null
            String other=cell.equals(op.group(2))?op.group(3):cell.equals(op.group(3))?op.group(2):null; // 按“cell 与左操作数相同”的判断结果选择 other 的取值
            if (other==null || !(other.equals(l.index()) || constant(other)!=null)) return null; // 检查表达式与循环下标的关系，有一项不合要求就返回 null
        } // 这个分支到这里结束
        String dest=null,value=null; // 记录扫描结束后改写的地址，以及写进去的新值
        for (BasicBlock b:List.of(outer,pre,exit)) for (String line:b.lines) { // 逐个处理这几个候选项
            if (line.contains("call ") || line.contains("atomic") || line.contains("alloca ") // 检查是否涉及额外的内存分配
                    || line.contains(" = phi ptr ") || line.contains("poison") || line.contains("undef")) return null; // 没有找到合适的结果，交给调用者尝试其他办法
            if (b==exit && line.endsWith(" = "+array+w.position())) // 检查出口是不是按获胜下标重新定位同一个数组元素
                dest=line.substring(0,line.indexOf(" = ")); // 取等号左侧定义的结果名
            if (!line.startsWith("store ")) continue; // 如果这条指令不是写入，就跳过这一项
            Matcher put=WRITE32.matcher(line); // 尝试匹配整数写入
            if (b!=exit || value!=null || !put.matches() || !put.group(2).equals(dest)) return null; // 检查整数写入的格式和操作数，有一项不合要求就返回 null
            value=put.group(1); // 从匹配结果中取出写入值
        } // 对 line 的处理结束，继续看下一项
        return value==null?null:new Carry(outer,start,value,cell,score,array); // 记录外层块、候选值、单元及评分表达式，条件不符就留空
    } // tracked 处理完毕

    private static String carried(String name,String seed,BasicBlock from,String next,BasicBlock tail) { // 拼接从入口和回边取值的 phi
        return name+" = phi i32 [ "+seed+", %"+from.name+" ], [ "+next+", %"+tail.name+" ]"; // 拼出 phi，第一次从入口取初值，后面从回边取更新值
    } // carried 处理完毕

    private boolean treeUsed; // 记下是否用过树形分组，避免重复生成这套结构
    private final class PartialRanks { // 按组保存局部胜者，再组合出全局胜者
        private static final int GROUP=8; // 把 GROUP 设为 8
        private final int first,step,count,groups; // 保存起点、步长、扫描次数和分组数
        private final Loop l; // 保存待改写的扫描循环
        private final Winner w; // 保存极值、下标和相等时的选择规则
        private final Carry r; // 记住外层循环会修改哪个元素，下一次据此更新
        private final boolean minimum,invert; // 记录是否找最小值，以及下标编码是否需要反转
        private final String type; // 记录存放分组结果的数组类型
        private String storage; // 保存分组结果数组在 IR 中的地址
        private List<String> out; // 指向当前要写入指令的那个块

        PartialRanks(Loop l,Winner w,Carry r,int first,int step,int count) { // 根据起点、步长和次数准备分组信息
            this.l=l; // 把传入的 l 保存在当前对象中
            this.w=w; // 把传入的 w 保存在当前对象中
            this.r=r; // 把传入的 r 保存在当前对象中
            this.first=first; // 把传入的首项保存在当前对象中
            this.step=step; // 把传入的每轮的步长保存在当前对象中
            this.count=count; // 把传入的出现次数保存在当前对象中
            groups=(count-1)/GROUP+1; // 用 (count-1)/GROUP 加上 1
            type="["+(groups*2)+" x i64]"; // 把各部分拼成类型
            minimum=w.predicate().equals("slt"); // 记下 w.predicate() 和“slt”是否相同
            invert=(step<0)^(minimum==w.last()); // 用 step<0 异或 minimum==w.last()
        } // 构造完成，后面可以使用这个对象
        private String emit(String rhs) { return ir.emit(out,rhs); } // 把指令写入当前块并取得结果名

        private String pointer(String i) { // 生成访问分组结果的指针
            return emit("getelementptr "+type+", ptr "+storage+", i32 0, i32 "+i); // 按元素类型和下标算地址，暂时不读写内存，返回结果名
        } // pointer 处理完毕

        private String prefer(String a,String b) { // 依据排序规则从两个比较键中择优
            String win=emit("icmp "+w.predicate()+" i64 "+a+", "+b); // 按原来的比较方式生成新的判断结果
            return emit("select i1 "+win+", i64 "+a+", i64 "+b); // win 为真时取 a，否则取 b，返回结果名
        } // prefer 处理完毕

        private String entry(String ordinal) { // 计算元素得分，把得分与位置编码到同一键
            String pos=ordinal; // 把 ordinal 作为位置
            if (step!=1) pos=emit("mul i32 "+pos+", "+step); // 若 step 不等于 1，就让 pos 乘以 step
            if (first!=0) pos=emit("add i32 "+pos+", "+first); // 若 first 不为零，就让 pos 加上 first
            String ptr=emit(r.array+pos); // 按选定的运算生成一条 IR，把结果名存入 ptr
            String v=emit("load i32, ptr "+ptr); // 从 ptr 指向的位置读出保存的值
            if (r.score!=null) v=emit(renameValues(r.score,Map.of(l.index(),pos,r.cell,v))); // 若 r.score 已经有值，就换成这份副本的名字，再生成对应的指令
            String rank=invert?emit("xor i32 "+pos+", -1"):pos; // 按“标记 invert 为真”的判断结果选择 rank 的取值
            String hi=emit("sext i32 "+v+" to i64"); // 保留符号，把 v 从 i32 转为 i64
            String top=emit("shl i64 "+hi+", 32"); // 把 hi 左移 32 位
            String lo=emit("zext i32 "+rank+" to i64"); // 高位补零，把 rank 从 i32 转为 i64
            return emit("or i64 "+top+", "+lo); // 合并 top 和 lo 中为 1 的位，返回结果名
        } // entry 处理完毕

        private String group(String id) { // 在组内成对比较得到该组的胜者
            String base=emit("mul i32 "+id+", "+GROUP); // 让 id 乘以 GROUP
            List<String> terms=new ArrayList<>(); // 准备存放参与计算的各项
            for (int k=0;k<GROUP;k++) { // 循环变量 k 从 0 开始，k 小于 GROUP 时继续
                String j=k==0?base:emit("add i32 "+base+", "+k); // 按“k 为零”的判断结果选择 j 的取值
                if (count%GROUP!=0 && k>=count%GROUP) { // 最后一组可能凑不满，只有可能越界的位置才需要额外检查
                    String valid=emit("icmp ult i32 "+j+", "+count); // 按无符号数判断 j 是否小于 count
                    j=emit("select i1 "+valid+", i32 "+j+", i32 "+(count-1)); // 用 select 根据条件取值，结果记作 j
                } // 这个分支到这里结束
                terms.add(entry(j)); // 把 entry(j) 加入 terms
            } // 本轮处理完，更新 k 再检查循环条件
            for (int width=1;width<GROUP;width*=2) // 每轮跨度加倍，把相邻两组合成更大的一组
                for (int a=0;a<GROUP;a+=2*width) // 循环变量 a 从 0 开始，a 小于 GROUP 时继续
                    terms.set(a,prefer(terms.get(a),terms.get(a+width))); // 把改写后的内容放回参与计算的各项的对应位置
            return terms.get(0); // 用 0 在参与计算的各项里查找对应项并返回
        } // group 处理完毕

        private void publish(BasicBlock exit,BasicBlock finish,String key,int after,String test, // 解码得分和位置，回填循环出口所需的状态
                             String previous,String score,String bound) { // 把上次的位置、更新后的分数和判断能否沿用的界限传进来
            out=finish.lines; // 取出 finish 中待处理的指令列表
            String hi=emit("ashr i64 "+key+", 32"); // 把 key 右移 32 位，保留符号
            String actual=emit("trunc i64 "+hi+" to i32"); // 只保留低位，把 hi 从 i64 转为 i32
            String where=emit("trunc i64 "+key+" to i32"); // 只保留低位，把 key 从 i64 转为 i32
            if (invert) where=emit("xor i32 "+where+", -1"); // 若标记 invert 为真，就找出 where 和 -1 不同的位
            out.add("br label %"+l.head().name); // 让当前块直接跳到循环头
            out=l.head().lines; // 取出循环头中待处理的指令列表
            out.clear(); // 清空新生成的指令，避免沿用上次的记录
            String v=ir.fresh(),p=ir.fresh(),limit=ir.fresh(); // 给选出的分数、位置和判断界限各分配一个临时名
            out.add(carried(v,score,l.before(),actual,finish)); // 收集新生成的指令，留给后面统一处理
            out.add(carried(p,previous,l.before(),where,finish)); // 收集新生成的指令，留给后面统一处理
            out.add(carried(limit,bound,l.before(),actual,finish)); // 收集新生成的指令，留给后面统一处理
            String init=l.initial().get(w.value()); // 查找从循环外第一次进入时带来的值
            String op=w.last()?(minimum?"sle":"sge"):w.predicate(); // 按“last 返回真”的判断结果选择运算符的取值
            String take=emit("icmp "+op+" i32 "+v+", "+init); // 按原来的比较方式生成新的判断结果
            out.add(w.value()+" = select i1 "+take+", i32 "+v+", i32 "+init); // 用 select 根据条件选出要保留的值
            out.add(w.position()+" = select i1 "+take+", i32 "+p+", i32 "+l.initial().get(w.position())); // 用 select 根据条件选出要保留的值
            out.add(l.index()+" = add i32 "+after+", 0"); // 加零让值保持不变，同时保留原来的结果名
            out.add(test+" = icmp eq i32 0, 1"); // 检查两边是否相等
            out.add("br label %"+exit.name); // 让当前块直接跳到 exit

            out=exit.lines; // 取出 exit 中待处理的指令列表
            String edge=out.remove(out.size()-1); // 移除 out.size()-1，把取出的内容留给 edge
            String next=r.value; // 取出 r.value，作为下一轮的值
            if (r.score!=null) next=emit(renameValues(r.score,Map.of(r.cell,next,l.index(),p))); // 若 r.score 已经有值，就换成这份副本的名字，再生成对应的指令
            String fail=minimum?"1":"-1"; // 标记 minimum 为真时取 1，否则取 “-1”
            String candidate=emit("select i1 "+take+", i32 "+next+", i32 "+fail); // take 为真时取 next，否则取 fail
            String threshold=emit("select i1 "+take+", i32 "+limit+", i32 0"); // 用 select 根据条件取值，结果记作 threshold
            out.add(edge); // 把 edge 加入 out
            r.outer.lines.add(0,carried(score,fail,r.start,candidate,exit)); // 向 r.outer 块追加新指令
            r.outer.lines.add(0,carried(bound,"0",r.start,threshold,exit)); // 向 r.outer 块追加新指令
        } // publish 处理完毕

        BasicBlock expand(Map<String,BasicBlock> blocks,BasicBlock exit,int after) { // 生成分组初始化、局部更新和结果合并路径
            BasicBlock pre=l.before(),build=block("p6tiles"),up=block("p6parents"); // 入口之后先建各组的结果，再由下往上合并
            String test=l.condition(); // 取得循环头用于条件跳转的比较结果名
            storage=ir.fresh(); // 分配一个新的 %p6opt 名字，避免和原有结果冲突
            blocks.get("entry").lines.add(0,storage+" = alloca "+type+", align 16"); // 为临时数据分配局部空间
            String fresh=ir.fresh(),previous=ir.fresh(); // 一个标记是不是第一次扫描，另一个记住上次赢的下标
            r.outer.lines.add(0,fresh+" = phi i1 [ true, %"+r.start.name+" ], [ false, %"+exit.name+" ]"); // 在汇合处选出实际走过的路径传来的布尔值
            r.outer.lines.add(0,carried(previous,Integer.toString(first),r.start,w.position(),exit)); // 向 r.outer 块追加新指令
            out=pre.lines; // 取出 pre 中待处理的指令列表
            out.remove(out.size()-1); // 从 out 去掉 out.size()-1
            String delta=emit("sub i32 "+(step>0?previous+", "+first:first+", "+previous)); // 用左边的值减去右边的值，结果记作 delta
            String within=emit("icmp ule i32 "+delta+", "+((count-1L)*Math.abs(step))); // 按无符号数判断左边是否小于等于右边
            String safe=emit("select i1 "+within+", i32 "+delta+", i32 0"); // 用 select 根据条件取值，结果记作 safe
            String dirty=emit("udiv i32 "+safe+", "+(GROUP*Math.abs(step))); // 求无符号整数商，结果记作 dirty
            String score=ir.fresh(),bound=ir.fresh(); // 给更新后的分数和复用它所需的界限各留一个名字
            String weak=minimum?"sle":"sge"; // 标记 minimum 为真时取 “sle”，否则取 “sge”
            String beats=emit("icmp "+weak+" i32 "+score+", "+bound); // 按原来的比较方式生成新的判断结果
            String against=w.last()?weak:w.predicate(); // last 返回真时取 weak，否则取 w.predicate()
            String chosen=emit("icmp "+against+" i32 "+score+", "+l.initial().get(w.value())); // 按原来的比较方式生成新的判断结果
            String cached=emit("and i1 "+beats+", "+chosen); // 所有条件都成立才通过
            out.add("br i1 "+cached+", label %"+l.head().name+", label %"+build.name); // 条件为真就去循环头，否则去 build

            out=build.lines; // 取出 build 中待处理的指令列表
            String id=ir.fresh(),next=ir.fresh(); // 分别记录本组编号和下一组编号
            out.add(carried(id,dirty,pre,next,build)); // 收集新生成的指令，留给后面统一处理
            String slot=emit("add i32 "+id+", "+groups); // 让 id 加上 groups
            String top=group(id); // 从匹配结果中取出匹配的内容
            out.add("store i64 "+top+", ptr "+pointer(slot)); // 把这次更新的结果写回目标地址
            out.add(next+" = add i32 "+id+", 1"); // 计算 id 加 1
            String parent=emit("lshr i32 "+slot+", 1"); // 把 slot 右移 1 位，高位补零
            String start=emit("select i1 "+fresh+", i32 "+(groups-1)+", i32 "+parent); // 用 select 根据条件取值，结果记作 start
            String more=emit("icmp ult i32 "+next+", "+groups); // 按无符号数判断 next 是否小于 groups
            String again=emit("and i1 "+fresh+", "+more); // 所有条件都成立才通过
            out.add("br i1 "+again+", label %"+build.name+", label %"+up.name); // 条件为真就去 build，否则去 up
            out=up.lines; // 取出 up 中待处理的指令列表
            String node=ir.fresh(),prior=ir.fresh(); // 保存当前节点和前一步传来的节点，沿树向上更新
            out.add(carried(node,start,build,prior,up)); // 收集新生成的指令，留给后面统一处理
            String left=emit("shl i32 "+node+", 1"); // 把 node 左移 1 位
            String right=emit("add i32 "+left+", 1"); // 让 left 加上 1
            String x=emit("load i64, ptr "+pointer(left)); // 从算好的地址读出保存的值
            String y=emit("load i64, ptr "+pointer(right)); // 从算好的地址读出保存的值
            String answer=prefer(x,y); // 依据排序规则从两个比较键中择优
            out.add("store i64 "+answer+", ptr "+pointer(node)); // 把这次更新的结果写回目标地址
            String below=emit("sub i32 "+node+", 1"); // 用 node 减去 1
            String above=emit("lshr i32 "+node+", 1"); // 把 node 右移 1 位，高位补零
            out.add(prior+" = select i1 "+fresh+", i32 "+below+", i32 "+above); // 用 select 根据条件选出要保留的值
            String loop=emit("icmp ugt i32 "+node+", 1"); // 按无符号数判断 node 是否大于 1
            BasicBlock finish=block("p6resolved"); // 创建新块，专门处理 “p6resolved” 这条路径
            out.add("br i1 "+loop+", label %"+up.name+", label %"+finish.name); // 条件为真就去 up，否则去 finish
            publish(exit,finish,answer,after,test,previous,score,bound); // 解码得分和位置，回填循环出口所需的状态
            blocks.put(finish.name,finish); // 把 finish 按标签加入块表
            blocks.remove(l.body().name); // 从块表移除已被替代的 l.body() 的标签
            blocks.put(build.name,build); // 把 build 按标签加入块表
            blocks.put(up.name,up); // 把 up 按标签加入块表
            treeUsed=true; // 把 treeUsed 标为真
            return l.head(); // 返回循环头
        } // expand 处理完毕
    } // PartialRanks 的定义到这里结束

    private BasicBlock block(String prefix) { // 创建具备唯一名称的基本块
        return new BasicBlock(prefix+ir.fresh().substring(1)); // 把各项信息合成 BasicBlock 返回
    } // block 处理完毕

    private record Finish(Map<String,String> state,List<String> body,String cmp, // 封装后续计算的状态、比较条件和界限
                          String limit,boolean minimum,String stateKey,int modulus) {} // 记住判断界限、取极值方向、要跟踪的变量和模数
    private Finish finishPlan(Loop l,Winner w,Carry r,BasicBlock exit) { // 检查获胜结果稳定后能否简化剩余迭代
        boolean minimum=w.predicate().equals("slt"); // 记下 w.predicate() 和“slt”是否相同
        String input=l.initial().get(w.value()); // 查找从循环外第一次进入时带来的值
        Integer bound=constant(input); // 检查 input 能否直接读成整数常量
        String key=null; // 暂时还没有找到查找键
        if (bound==null) { // 这里处理 bound 还没确定的情况
            for (String line:l.before().lines) if (line.startsWith(input+" = srem i32 ")) { // 逐行检查前置块的指令
                Matcher op=BINARY.matcher(line.substring(input.length()+3)); // 按整数二元运算的格式匹配，提取运算符和左右两项
                if (!op.matches()) return null; // 如果没有匹配到整数二元运算，就返回 null
                Integer d=constant(op.group(3)); // 检查右操作数能否直接读成整数常量
                if (d==null || d<2 || d>64) return null; // 如果 d 还没确定或 d 小于 2 或 d 大于 64，就返回 null
                bound=minimum?d-1:1-d; // 标记 minimum 为真时取 d-1，否则取 1-d
                key=op.group(2); // 从匹配结果中取出左操作数
            } // 这个分支到这里结束
            if (bound==null) return null; // bound 还没确定时，返回 null
        } // 这个分支到这里结束
        Span range=ir.vectors.loadRange(w.candidate()); // 查询被加载元素的已知范围
        if (minimum?range.hi()<bound:range.lo()>bound) return null; // 检查取值范围和符号限制，满足条件时不再尝试，返回 null
        BasicBlock parent=r.outer; // 取出 r.outer，作为上级块
        Matcher branch=COND.matcher(terminator(parent)); // 尝试提取分支条件以及真、假两个去向
        if (!branch.matches() || !branch.group(2).equals(l.before().name) // 检查条件跳转的格式和操作数
                || branch.group(3).equals(l.before().name) || parent.lines.size()<3) return null; // 没有找到合适的结果，交给调用者尝试其他办法
        String cmp=parent.lines.get(parent.lines.size()-2); // 取倒数第二行，也就是末尾跳转之前的指令
        if (!cmp.startsWith(branch.group(1)+" = icmp ")) return null; // 检查匹配到的操作数是否符合要求，满足条件时不再尝试，返回 null
        Map<String,String> state=new LinkedHashMap<>(); // 建表记录本轮各状态的值
        for (int i=0;i+2<parent.lines.size();i++) { // 用 i 逐项遍历上级块的指令
            String line=parent.lines.get(i); // 取出上级块的指令中下标为 i 的那一行
            int end=line.indexOf(" = phi i32 "); // 查找“= phi i32”首次出现的位置
            String next=edgeValue(line,exit.name); // 从 phi 中找出来自出口块的标签的值
            if (end<0 || next==null) return null; // 如果 end 小于 0 或 next 还没确定时，返回 null
            state.put(line.substring(0,end),next); // 把这次算出的值记到 state，后面用同一名字就能取到
        } // 本轮处理完，更新 i 再检查循环条件
        List<String> lines=new ArrayList<>(); // 准备存放指令文本
        for (BasicBlock b:List.of(l.before(),exit)) for (int i=0;i+1<b.lines.size();i++) { // 逐个处理这几个候选项
            String line=b.lines.get(i); // 取出 b 的指令中下标为 i 的那一行
            if (line.contains(" = phi ") || lines.size()>=48) return null; // 如果 line 中有 “= phi”或指令的数量至少为 48，就返回 null
            lines.add(line); // 把这条指令原样加入新列表
        } // 本轮处理完，更新 i 再检查循环条件
        int modulus=0; // 把模数设为 0
        String next=key==null?null:state.get(key); // 按名字查找当前这一步可以使用的值，条件不符就留空
        if (next!=null) for (String line:lines) if (line.startsWith(next+" = srem i32 ")) { // 这里处理 next 已经有值的情况
            Matcher op=BINARY.matcher(line.substring(next.length()+3)); // 按整数二元运算的格式匹配，提取运算符和左右两项
            if (!op.matches()) break; // 如果没有匹配到整数二元运算，就停止这次查找
            Integer d=constant(op.group(3)); // 检查右操作数能否直接读成整数常量
            if (d==null || d<2) break; // 如果 d 还没确定或 d 小于 2，就停止这次查找
            Map<String,Span> env=new HashMap<>(); // 建表记录变量当前对应的值
            Span restricted=minimum?new Span(1L-d,0):new Span(0,d-1L); // 根据条件在 new Span(1L-d,0) 和 new Span(0,d-1L) 中选一个
            env.put(key,restricted); // 把 key 对应的值更新为 restricted
            env.put(w.position(),Span.get(env,l.initial().get(w.position()))); // 把 w 的位置对应的值更新为对应值的范围
            for (String action:lines) { // 从指令中逐个取出 action
                int at=action.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
                if (at>0) env.put(action.substring(0,at),Span.infer(env,action.substring(at+3))); // 若 at 大于 0，就把这次算出的值记到 env，后面用同一名字就能取到
            } // 对 action 的处理结束，继续看下一项
            Span out=Span.get(env,next); // 查询 env 的范围，常量本身就是上下界
            if (out.lo()>=restricted.lo() && out.hi()<=restricted.hi()) modulus=d; // 检查取值范围和符号限制，符合条件时把 modulus 改为 d
            break; // 退出这层循环，不再检查后面的项
        } // 这个分支到这里结束
        return new Finish(state,lines,cmp.substring(cmp.indexOf(" = ")+3),bound.toString(),minimum,key,modulus); // 把各项信息合成 Finish 返回
    } // finishPlan 处理完毕

    private void finish(Map<String,BasicBlock> blocks,Loop l,Winner w,Carry r,BasicBlock exit, // 构造稳定性检查与后续重复执行路径
                        Finish plan,String best,int after) { // 用当前最佳分数和循环结束下标，判断剩下几次能否省去扫描
        BasicBlock guard=block("p6settled"),work=block("p6repeat"); // 一个块检查是否继续，另一个块只执行仍需要的外层工作
        Map<String,String> m=new LinkedHashMap<>(); // 用 m 保存对应关系，保留插入顺序
        for (String name:plan.state.keySet()) m.put(name,ir.fresh()); // 依次检查 plan.state 中登记的名字，在 m 中记录 name 对应新的临时名
        for (String line:plan.body) { // 从 plan.body 中逐个取出 line
            int at=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            if (at>0) m.put(line.substring(0,at),ir.fresh()); // 若 at 大于 0，就把对应关系存进 m，稍后按键查找
        } // 对 line 的处理结束，继续看下一项
        m.put(w.position(),l.initial().get(w.position())); // 把对应关系存进 m，稍后按键查找
        m.put(w.value(),renameValues(l.initial().get(w.value()),m)); // 把对应关系存进 m，稍后按键查找
        m.put(l.index(),Integer.toString(after)); // 把对应关系存进 m，稍后按键查找
        m.put(l.condition(),"false"); // 在 m 中记录 l 的循环条件对应假
        for (var e:plan.state.entrySet()) // 逐项取出 plan.state 里的键和对应的值
            guard.lines.add(carried(m.get(e.getKey()),e.getValue(),exit,renameValues(e.getValue(),m),work)); // 复制这条指令，同时换成当前路径的新名字
        String more=ir.emit(guard.lines,renameValues(plan.cmp,m)); // 换成这份副本的名字，再生成对应的指令
        guard.lines.add("br i1 "+more+", label %"+work.name+", label %"+r.outer.name); // 条件为真就去 work，否则去 r.outer
        for (String line:plan.body) work.lines.add(renameValues(line,m)); // 从 plan.body 中逐个取出 line，复制这条指令，同时换成当前路径的新名字
        work.lines.add("br label %"+guard.name); // 让当前块直接跳到 guard
        for (int i=0;i+2<r.outer.lines.size();i++) { // 用 i 逐项遍历 r.outer 的指令
            String line=r.outer.lines.get(i); // 取出 r.outer 的指令中下标为 i 的那一行
            String key=line.substring(0,line.indexOf(" = ")); // 取等号左侧定义的结果名
            String value=m.getOrDefault(key,edgeValue(line,r.start.name)); // 优先查 m，查不到就用备用值
            r.outer.lines.set(i,line+", [ "+value+", %"+guard.name+" ]"); // 把改写后的内容放回 r.outer 的指令的对应位置
        } // 本轮处理完，更新 i 再检查循环条件
        String cmp=plan.minimum?(w.last()?"sgt":"sge"):(w.last()?"slt":"sle"); // 相等时选谁会影响能否提前结束，所以这里要区分严格比较
        exit.lines.remove(exit.lines.size()-1); // 移除 exit 的旧终结指令，为新跳转留位置
        String done=ir.emit(exit.lines,"icmp "+cmp+" i32 "+best+", "+plan.limit); // 按原来的比较方式生成新的判断结果
        if (plan.modulus!=0) { // 这里处理 plan.modulus 不为零的情况
            String start=plan.stateKey; // 取出 plan.stateKey，作为起点
            if (plan.minimum) // 找最小值时，先平移负余数的范围，再统一做无符号检查
                start=ir.emit(exit.lines,"add i32 "+start+", "+(plan.modulus-1)); // 把两项加起来，结果记作 start
            String sign=ir.emit(exit.lines,"icmp ult i32 "+start+", "+plan.modulus); // 按无符号数判断左边是否小于右边
            String zero=ir.emit(exit.lines,"icmp "+cmp+" i32 "+best+", 0"); // 按原来的比较方式生成新的判断结果
            String extra=ir.emit(exit.lines,"and i1 "+sign+", "+zero); // 所有条件都成立才通过
            done=ir.emit(exit.lines,"or i1 "+done+", "+extra); // 任一条件成立就通过
        } // 这个分支到这里结束
        exit.lines.add("br i1 "+done+", label %"+guard.name+", label %"+r.outer.name); // 条件为真就去 guard，否则去 r.outer
        blocks.put(guard.name,guard); // 把 guard 按标签加入块表
        blocks.put(work.name,work); // 把 work 按标签加入块表
    } // finish 处理完毕

    BasicBlock split(Map<String,BasicBlock> blocks,Loop l,BasicBlock exit,int step,boolean inclusive) { // 旧的最大值若被改小，要检查其他候选。相同最大值还可能对应不同下标
        if (step==0 || step==Integer.MIN_VALUE || l.instructions().size()>7) return null; // 如果 step 为零或 step 等于整数下限或循环体内的指令数大于 7，就返回 null
        int first=constant(l.start()),end=constant(l.limit()); // 分别尝试把这几个操作数解析成常量，不能确定时保留 null
        long distance=(step>0?(long)end-first:(long)first-end)+(inclusive?1:0); // 根据前面的值计算间距
        if (distance<=0 || first<0) return null; // 如果 distance 不超过 0 或 first 小于 0，就返回 null
        long count=(distance-1)/Math.abs(step)+1; // 根据前面的值计算次数
        long after=first+count*step,last=after-step; // after 是退出时的下标，退一个步长就是最后访问的位置
        if (count<3 || count>Integer.MAX_VALUE || after<Integer.MIN_VALUE // 检查结果是否会超出整数范围
                || after>Integer.MAX_VALUE || last<0) return null; // 没有找到合适的结果，交给调用者尝试其他办法
        Winner w=ir.vectors.indexedExtremum(l,step<0); // 找出同时维护极值与位置的循环
        if (w==null) return null; // w 还没确定时，返回 null
        Carry r=tracked(blocks,l,w,exit); // 识别外层循环传递的候选及受影响的单元
        if (r==null) return null; // r 还没确定时，返回 null
        if (!treeUsed && count>=512 && (count>=2048 || constant(r.value)==null) && count<=131072L) // 检查所需信息是否齐全，满足条件时提前返回
            return new PartialRanks(l,w,r,first,step,(int)count).expand(blocks,exit,(int)after); // 为长数组分组保存局部极值，更新时只重算有关的组和上层结果
        boolean displaced=ir.vectors.firstWins(l,w); // 检查首个候选是否必然优于初始值
        Integer seed=constant(l.initial().get(w.position())); // 检查这个操作数能否直接读成整数常量
        boolean separate=seed!=null && (seed<Math.min(first,last) || seed>Math.max(first,last)); // 初始下标落在扫描区间外，就不可能与扫描项指向同一位置
        Finish closure=!displaced && separate && count<=96 && r.score==null // 检查获胜结果稳定后能否简化剩余迭代，条件不符就留空
                && (count>=5 || constant(l.initial().get(w.value()))!=null) // 很短的扫描还要求初始极值已知，才值得继续尝试
                ?finishPlan(l,w,r,exit):null; // 条件都符合才分析能否提前结束后续扫描
        if (closure==null && (!displaced && count<9 || count<6 && constant(r.value)!=null)) return null; // 检查所需信息是否齐全，满足条件时不再尝试，返回 null
        ir.vectors.forwardWinner(l,w,exit,displaced); // 用已知的获胜值替换出口处的重复读取
        BasicBlock pre=l.before(),join=l.head(),body=l.body(); // 分别取原入口、用于汇合结果的循环头和原扫描体
        BasicBlock begin=block("p6refresh"),miss=block("p6rescan"); // 分开安排检查旧结果和重新扫描两条路径
        boolean minimum=w.predicate().equals("slt"); // 记下 w.predicate() 和“slt”是否相同
        String weak=minimum?"sle":"sge"; // 标记 minimum 为真时取 “sle”，否则取 “sge”
        String fail=minimum?"1":"-1"; // 标记 minimum 为真时取 1，否则取 “-1”
        String previous=ir.fresh(),position=ir.fresh(),bound=ir.fresh(); // 预留上次的分数、对应下标和能继续使用它的界限
        pre.lines.remove(pre.lines.size()-1); // 移除 pre 的旧终结指令，为新跳转留位置
        String ready=ir.emit(pre.lines,"icmp "+weak+" i32 "+previous+", "+bound); // 按原来的比较方式生成新的判断结果
        pre.lines.add("br i1 "+ready+", label %"+join.name+", label %"+begin.name); // 条件为真就去 join，否则去 begin
        begin.lines.add("br label %"+miss.name); // 让当前块直接跳到 miss

        Map<String,String> local=new LinkedHashMap<>(); // 用 local 保存对应关系，保留插入顺序
        for (String k:l.initial().keySet()) local.put(k,ir.fresh()); // 逐个检查循环头里需要从上一轮传过来的值，把 k 对应的值更新为新的临时名
        String test=l.condition(); // 取得循环头用于条件跳转的比较结果名
        local.put(test,ir.fresh()); // 把 test 对应的值更新为新的临时名
        for (String k:l.initial().keySet()) { // 逐个检查循环头里需要从上一轮传过来的值
            String init=k.equals(w.value())?(minimum?"2147483647":"-2147483648"):l.start(); // 按“k 与 w 的值相同”的判断结果选择初值的取值
            miss.lines.add(carried(local.get(k),init,begin,renameValues(l.next().get(k),local),body)); // 复制这条指令，同时换成当前路径的新名字
        } // 对 k 的处理结束，继续看下一项
        miss.lines.add(renameValues(join.lines.get(join.lines.size()-2),local)); // 复制这条指令，同时换成当前路径的新名字
        miss.lines.add("br i1 "+local.get(test)+", label %"+body.name+", label %"+join.name); // 条件为真就去 body，否则去 join
        for (int i=0;i<body.lines.size()-1;i++) // 按下标逐行扫描当前块，注意末尾跳转和普通计算的分界
            body.lines.set(i,renameValues(body.lines.get(i),local)); // 修改原指令引用的名字，保持定义和使用一致
        body.lines.set(body.lines.size()-1,"br label %"+miss.name); // 让当前块直接跳到 miss

        List<String> code=join.lines; // 取出 join 中待处理的指令列表
        code.clear(); // 清空将要生成的指令，避免沿用上次的记录
        String value=displaced?w.value():ir.fresh(),index=displaced?w.position():ir.fresh(); // 首项肯定胜过初值时可直接沿用原名，否则先存中间结果
        String limit=ir.fresh(); // 分配一个新的 %p6opt 名字，避免和原有结果冲突
        code.add(carried(value,previous,pre,local.get(w.value()),miss)); // 收集将要生成的指令，留给后面统一处理
        code.add(carried(index,position,pre,local.get(w.position()),miss)); // 收集将要生成的指令，留给后面统一处理
        code.add(carried(limit,bound,pre,local.get(w.value()),miss)); // 收集将要生成的指令，留给后面统一处理
        String next=r.value; // 取出 r.value，作为下一轮的值
        String endLine=exit.lines.remove(exit.lines.size()-1); // 移除指定位置的项，把取出的内容留给 endLine
        if (r.score!=null) // r.score 已经有值时，换成这份副本的名字，再生成对应的指令
            next=ir.emit(exit.lines,renameValues(r.score,Map.of(r.cell,next,l.index(),index))); // 换成这份副本的名字，再生成对应的指令
        if (!displaced) { // 这里处理标记 displaced 为假的情况
            String pred=w.last()?weak:w.predicate(); // last 返回真时取 weak，否则取 w.predicate()
            String initial=l.initial().get(w.value()); // 查找从循环外第一次进入时带来的值
            String take=ir.emit(code,"icmp "+pred+" i32 "+value+", "+initial); // 按原来的比较方式生成新的判断结果
            String pick="select i1 "+take+", i32 "; // 拼出 select 的判断条件和候选值
            code.add(w.value()+" = "+pick+value+", i32 "+initial); // 把结果名和改写后的表达式拼成一条指令
            code.add(w.position()+" = "+pick+index+", i32 "+l.initial().get(w.position())); // 把结果名和改写后的表达式拼成一条指令
            if (separate) next=ir.emit(exit.lines,pick+next+", i32 "+value); // 若标记 separate 为真，就按选定的运算生成一条 IR，把结果名存入 next
            else { // 初始下标可能也在数组里，不能直接假设旧结果仍有效
                next=ir.emit(exit.lines,pick+next+", i32 "+fail); // 按选定的运算生成一条 IR，把结果名存入 next
                limit=ir.emit(exit.lines,pick+limit+", i32 0"); // 按选定的运算生成一条 IR，把结果名存入 limit
            } // 另一种情况也处理完毕
        } // 这个分支到这里结束
        code.add(l.index()+" = add i32 "+after+", 0"); // 加零让值保持不变，同时保留原来的结果名
        code.add(test+" = icmp eq i32 0, 1"); // 检查两边是否相等
        code.add("br label %"+exit.name); // 让当前块直接跳到 exit
        exit.lines.add(endLine); // 向 exit 块追加 endLine
        r.outer.lines.add(0,carried(previous,fail,r.start,next,exit)); // 向 r.outer 块追加新指令
        r.outer.lines.add(0,carried(position,"0",r.start,index,exit)); // 向 r.outer 块追加新指令
        r.outer.lines.add(0,carried(bound,"0",r.start,limit,exit)); // 向 r.outer 块追加新指令
        blocks.put(begin.name,begin); // 把 begin 按标签加入块表
        blocks.put(miss.name,miss); // 把 miss 按标签加入块表
        if (closure!=null) finish(blocks,l,w,r,exit,closure,value,(int)after); // 若 closure 已经有值，就构造稳定性检查与后续重复执行路径
        return miss; // 返回 miss，供调用者继续使用
    } // split 处理完毕
} // WinnerReuse 的定义到这里结束

final class IncrementalFold { // 把可跟踪的重复归约转成增量维护
    private static final Pattern CELL=Pattern.compile("getelementptr \\[(\\d+) x i32\\], ptr (%\\w+), i32 0, i32 (\\S+)"); // 定义正则，后面用来识别数组单元
    private final Optimizer ir; // 保存共享的优化器，生成临时名和调用其他优化时用它
    private final Loop loop; // 保存准备改成增量计算的循环
    private final Map<String,String> defs=new LinkedHashMap<>(); // 建表记录每个名字对应的定义
    private final Set<String> bases=new LinkedHashSet<>(); // 用集合记录数组基址
    private final Map<String,String> readFrom=new LinkedHashMap<>(); // 建表记录每次读取的来源
    private final Set<String> needed=new LinkedHashSet<>(); // 用集合记录计算结果所需的名字
    private final Map<String,Integer> coefficients=new LinkedHashMap<>(); // 建表记录各项的系数
    private int a,d,lo,hi,first,last,step,count; // 保存旧值的系数、模数、下标范围和遍历顺序
    private long cap,factor; // cap 是允许的上限，factor 是走完整个循环后的放大倍数
    private String carry,seed,term; // 分别记住跨轮累积值、它的初值和更新时的计算项
    private final Set<String> varying=new HashSet<>(); // 用集合记录随循环变化的值
    private boolean affine=true; // 把 affine 标为真

    IncrementalFold(Optimizer ir,Loop loop) { this.ir=ir; this.loop=loop; } // 保存当前优化器及其共享状态

    private boolean privateCell(BasicBlock entry,Matcher m) { // 确认地址来自入口处的私有数组
        Integer length=constant(m.group(1)); // 检查 m 匹配出的第 1 项能否直接读成整数常量
        return length!=null && entry.lines.contains(m.group(2)+" = alloca ["+length+" x i32]"); // 检查是否涉及额外的内存分配
    } // privateCell 处理完毕

    private boolean collect(String x,BasicBlock entry) { // 收集一次贡献计算依赖的定义和数组读取
        if (constant(x)!=null || x.equals(loop.index()) || x.equals(carry) || needed.contains(x)) return true; // 检查表达式与循环下标的关系，匹配成功就返回真
        String rhs=defs.get(x); // 找到生成 x 的那条指令
        if (rhs==null) return x.startsWith("%") && !varying.contains(x); // rhs 还没确定时，提前返回
        Matcher read=READ32.matcher(x+" = "+rhs); // 尝试匹配整数读取
        if (read.matches()) { // 匹配到整数读取时进入这个分支
            Matcher cell=CELL.matcher(defs.getOrDefault(read.group(2),"")); // 尝试匹配数组单元
            if (!cell.matches() || !privateCell(entry,cell) || constant(cell.group(1))<=hi // 检查数组单元的格式和操作数
                    || !cell.group(3).equals(loop.index())) return false; // 返回假，表示这个条件不成立
            bases.add(cell.group(2)); // 把 cell 匹配出的第 2 项加入 bases
            readFrom.put(x,cell.group(2)); // 记下每次读取的来源，按 x 查找
            needed.add(read.group(2)); // 把读取地址记入计算结果所需的名字的集合
        } else { // 不是直接读取数组时，继续拆解生成这个值的运算
            Matcher op=BINARY.matcher(rhs); // 按整数二元运算的格式匹配，提取运算符和左右两项
            if (!op.matches() || !collect(op.group(2),entry) || !collect(op.group(3),entry)) return false; // 如果没有匹配到整数二元运算或 collect 的检查未通过或 collect 的检查未通过，就返回假
            int left=coefficients.getOrDefault(op.group(2),0),right=coefficients.getOrDefault(op.group(3),0); // 分别查出左右两项中原累积值的系数
            if (left!=0 || right!=0) { // 这里处理 left 不为零或 right 不为零的情况
                Integer k=constant(op.group(3)),v=constant(op.group(2)); // 分别尝试把这几个操作数解析成常量，不能确定时保留 null
                int scale; // 准备计算这一步过后原累积值的系数
                switch (op.group(1)) { // 根据运算符决定系数如何变化
                    case "add" -> scale=left+right; // 相加时两边的系数也相加
                    case "sub" -> scale=left-right; // 相减时用左边的系数减去右边的
                    case "mul" -> { // 乘法需要另一项是常数，才能按固定倍数更新系数
                        if (k!=null) scale=left*k; // 若 k 已经有值，就用 left 乘以 k，算出缩放倍数
                        else if (v!=null) scale=right*v; // 若 v 已经有值，就用 right 乘以 v，算出缩放倍数
                        else { affine=false; scale=0; } // 把 affine 标为假
                    } // 结束按不同情况选择处理方式
                    case "shl" -> scale=left<<k; // 左移多少位，系数也跟着左移多少位
                    default -> { affine=false; scale=0; } // 遇到其他运算，标记为无法写成固定倍数加偏移
                } // 结束按不同情况选择处理方式
                coefficients.put(x,scale); // 记下各项的系数，按 x 查找
            } // 这个分支到这里结束
        } // 这一类指令的匹配处理完成
        needed.add(x); // 把 x 记入计算结果所需的名字的集合
        return true; // 返回真，表示这个条件成立
    } // collect 处理完毕

    private boolean recognize(BasicBlock entry) { // 检查递推式、步长、初值及可维护的项
        for (String line:loop.instructions()) { // 按原顺序检查循环体里的每条计算指令
            int at=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            if (at<=0 || line.contains("undef") || line.contains("poison")) return false; // 如果 at 不超过 0 或 line 中有 “undef”或 line 中有 “poison”，就返回假
            String rhs=line.substring(at+3); // 跳过等号和空格，只保留右侧的计算内容
            if (!READ32.matcher(line).matches() && !CELL.matcher(rhs).matches()) { // 这里处理没有匹配到整数读取且没有匹配到数组单元的情况
                Matcher op=BINARY.matcher(rhs); // 按整数二元运算的格式匹配，提取运算符和左右两项
                if (!op.matches()) return false; // 如果没有匹配到整数二元运算，就返回假
                Integer k=constant(op.group(3)); // 检查右操作数能否直接读成整数常量
                switch (op.group(1)) { // 逐种检查允许在更新位置重新计算的运算
                    case "add","sub","mul" -> {} // 加减乘可以直接保留，无需再检查参数
                    case "shl" -> { if (k==null || k<0 || k>=32) return false; } // 左移位数必须已知且小于 32，也不能为负
                    case "srem","sdiv" -> { if (k==null || k<=1) return false; } // 这里仅处理除数是大于 1 的常量的除法和取余
                    default -> { return false; } // 其他运算不在允许范围内，放弃本次改写
                } // 结束按不同情况选择处理方式
            } // 这个分支到这里结束
            defs.put(line.substring(0,at),rhs); // 按结果名记住生成它的指令，方便稍后反查
        } // 对 line 的处理结束，继续看下一项
        for (String key:loop.initial().keySet()) if (!key.equals(loop.index())) carry=key; // 逐个检查循环头里需要从上一轮传过来的值
        seed=loop.initial().get(carry); // 查找从循环外第一次进入时带来的值
        if (seed==null || constant(seed)==null && !seed.startsWith("%")) return false; // 检查所需信息是否齐全，有一项不合要求就返回假
        term=loop.next().get(carry); // 查找下一轮要接着用的值，对应 carry
        Matcher lastOp=BINARY.matcher(defs.getOrDefault(term,"")); // 按整数二元运算的格式匹配，提取运算符和左右两项
        if (!lastOp.matches()) return false; // 如果没有匹配到整数二元运算，就返回假
        if (lastOp.group(1).equals("srem")) { // 这里处理操作是 srem 的情况
            d=constant(lastOp.group(3)); // 检查右操作数能否直接读成整数常量
            term=lastOp.group(2); // 从匹配结果中取出左操作数
        } // 这个分支到这里结束
        coefficients.put(carry,1); // 记下各项的系数，按 carry 查找
        if (!collect(term,entry) || bases.isEmpty()) return false; // 如果 collect 的检查未通过或数组基址为空，就返回假
        a=coefficients.getOrDefault(term,0); // 优先查各项的系数，查不到就用 0
        if (d>0) cap=Integer.MAX_VALUE-(long)a*(d-1); // 若 d 大于 0，就用整数上限减去 (long)a*(d-1)
        return true; // 返回真，表示这个条件成立
    } // recognize 处理完毕

    private String op(List<String> code,String text) { return ir.emit(code,text); } // 发出计算指令并取得结果名
    private BasicBlock block(String kind) { return new BasicBlock("p6fold"+kind+ir.fresh().substring(1)); } // 为增量路径创建命名唯一的块

    private String evaluate(List<String> code,String i,String changed,String replacement) { // 在指定位置计算贡献，允许代入写入后的值
        Map<String,String> names=new LinkedHashMap<>(); // 建表记录原名和新值的对应关系
        names.put(loop.index(),i); // 登记替换关系，后面用 i 代替循环下标
        names.put(carry,"0"); // 登记替换关系，后面用 0 代替 carry
        for (var e:defs.entrySet()) { // 逐项取出 defs 里的键和对应的值
            String key=e.getKey(); // 取出当前表项的键，定位对应的查找键
            if (!needed.contains(key)) continue; // 如果 needed 中没有 key，就跳过这一项
            if (replacement!=null && changed.equals(readFrom.get(key))) names.put(key,replacement); // 检查所需信息是否齐全
            else names.put(key,op(code,renameValues(e.getValue(),names))); // 记住原名字对应的新值，改写后续引用时直接查表
        } // 对 e 的处理结束，继续看下一项
        return names.get(term); // 查出 term 在替换表里对应的新值并返回
    } // evaluate 处理完毕

    private long product(long x,long y) { return d==0?(int)(x*y):x*y%d; } // 按整数回绕或指定模数计算乘积

    private String initialize(Map<String,BasicBlock> blocks,BasicBlock gate,BasicBlock use,String tag) { // 检查缓存标记，必要时扫描并计算初始贡献
        if (d==0) { // 这里处理 d 为零的情况
            gate.lines.add("br label %"+use.name); // 让当前块直接跳到 use
            return tag; // 返回 tag，供调用者继续使用
        } // 上面的情况会直接返回，其余情况继续往下判断
        BasicBlock scan=block("scan"); // 创建新块，专门处理 “scan” 这条路径
        blocks.put(scan.name,scan); // 把 scan 按标签加入块表
        String fresh=op(gate.lines,"icmp eq i64 "+tag+", -2"); // 判断 tag 是否等于 -2
        gate.lines.add("br i1 "+fresh+", label %"+scan.name+", label %"+use.name); // 条件为真就去 scan，否则去 use
        List<String> c=scan.lines; // 取出 scan 中待处理的指令列表
        String i=ir.fresh(),h=ir.fresh(); // 给第一次扫描的下标和逐步累积的结果分别取名
        String t=evaluate(c,i,null,null); // 在指定位置计算贡献，允许代入写入后的值
        String ok=op(c,"icmp ule i32 "+t+", "+cap); // 按无符号数判断 t 是否小于等于 cap
        String mul=op(c,"mul i32 "+h+", "+a); // 让 h 乘以 a
        String sum=op(c,"add i32 "+mul+", "+t); // 让 mul 加上 t
        String value=op(c,"srem i32 "+sum+", "+d); // 取 sum 除以 d 的余数
        String next=op(c,"add i32 "+i+", "+step); // 让 i 加上 step
        String more=op(c,"icmp ne i32 "+i+", "+last); // 判断 i 是否不等于 last
        String repeat=op(c,"and i1 "+more+", "+ok); // 所有条件都成立才通过
        String wide=op(c,"zext i32 "+value+" to i64"); // 高位补零，把 value 从 i32 转为 i64
        String initial=op(c,"select i1 "+ok+", i64 "+wide+", i64 -1"); // 用 select 根据条件取值，结果记作 initial
        c.add(0,i+" = phi i32 [ "+first+", %"+gate.name+" ], [ "+next+", %"+scan.name+" ]"); // 为每条来边列出对应的值，运行时只取其中一个
        c.add(0,h+" = phi i32 [ 0, %"+gate.name+" ], [ "+value+", %"+scan.name+" ]"); // 为每条来边列出对应的值，运行时只取其中一个
        c.add("br i1 "+repeat+", label %"+scan.name+", label %"+use.name); // 条件为真就去 scan，否则去 use
        return op(use.lines,"phi i64 [ "+tag+", %"+gate.name+" ], [ "+initial+", %"+scan.name+" ]"); // 为每条来边列出对应的值，运行时只取其中一个，返回结果名
    } // initialize 处理完毕

    private String apply(List<String> c,String bias) { // 合并初值的影响与累计偏移，得到归约结果
        if (d==0) { // 这里处理 d 为零的情况
            String low=op(c,"trunc i64 "+bias+" to i32"); // 只保留低位，把 bias 从 i64 转为 i32
            String m=op(c,"mul i32 "+seed+", "+factor); // 让 seed 乘以 factor
            return op(c,"add i32 "+m+", "+low); // 让 m 加上 low，返回结果名
        } // 上面的情况会直接返回，其余情况继续往下判断
        String input=op(c,"zext i32 "+seed+" to i64"); // 高位补零，把 seed 从 i32 转为 i64
        String m=op(c,"mul i64 "+input+", "+factor); // 让 input 乘以 factor
        String sum=op(c,"add i64 "+bias+", "+m); // 让 bias 加上 m
        String r=op(c,"urem i64 "+sum+", "+d); // 按无符号数取 sum 除以 d 的余数
        return op(c,"trunc i64 "+r+" to i32"); // 只保留低位，把 r 从 i64 转为 i32
    } // apply 处理完毕

    private String update(List<String> c,String bias,String base,String stored,String pos) { // 例如总和为 30，把某一项从 7 改成 10，只需算 30-7+10
        String prev=evaluate(c,pos,null,null); // 在指定位置计算贡献，允许代入写入后的值
        String now=evaluate(c,pos,base,stored); // 在指定位置计算贡献，允许代入写入后的值
        String delta=op(c,"sub i32 "+now+", "+prev); // 用 now 减去 prev
        String power=op(c,"sub i32 "+(step>0?last+", "+pos:pos+", "+last)); // 用左边的值减去右边的值，结果记作 power
        if (Math.abs(step)>1) power=op(c,"udiv i32 "+power+", "+Math.abs(step)); // 若 Math.abs(step) 大于 1，就求无符号整数商，结果记作 power
        boolean narrow=d>0 && d<=(1<<21) && a>1; // 模数较小且系数大于一时，尝试用乘法加移位求余
        long inv=narrow?Long.divideUnsigned(-1L,d)+1:0; // 按“标记 narrow 为真”的判断结果选择 inv 的取值
        if (narrow) { // 这里处理标记 narrow 为真的情况
            String r=op(c,"srem i32 "+delta+", "+d); // 取 delta 除以 d 的余数
            String neg=op(c,"icmp slt i32 "+r+", 0"); // 判断 r 是否小于 0
            String plus=op(c,"add i32 "+r+", "+d); // 让 r 加上 d
            String fixed=op(c,"select i1 "+neg+", i32 "+plus+", i32 "+r); // neg 为真时取 plus，否则取 r
            delta=op(c,"zext i32 "+fixed+" to i64"); // 高位补零，把 fixed 从 i32 转为 i64
        } else if (d!=0) delta=op(c,"sext i32 "+delta+" to i64"); // 若 d 不为零，就保留符号扩宽整数，给中间计算留出空间
        long k=d==0?a:a%d; // d 为零时取 a，否则取 a%d
        String type=d==0?"i32":"i64"; // d 为零时取 “i32”，否则取 “i64”
        for (long bit=1;bit<count && k!=1;bit<<=1) { // 每轮跨度加倍，把相邻两组合成更大的一组
            String mask=op(c,"and i32 "+power+", "+bit); // 保留 power 和 bit 中同时为 1 的位
            String set=op(c,"icmp ne i32 "+mask+", 0"); // 判断 mask 是否不等于 0
            if (narrow) { // 这里处理标记 narrow 为真的情况
                String weight=op(c,"select i1 "+set+", i64 "+(inv*k)+", i64 "+inv); // 用 select 根据条件取值，结果记作 weight
                String low=op(c,"mul i64 "+delta+", "+weight); // 让 delta 乘以 weight
                String wide=op(c,"zext i64 "+low+" to i128"); // 高位补零，把 low 从 i64 转为 i128
                String prod=op(c,"mul i128 "+wide+", "+d); // 让 wide 乘以 d
                String high=op(c,"lshr i128 "+prod+", 64"); // 把 prod 右移 64 位，高位补零
                delta=op(c,"trunc i128 "+high+" to i64"); // 只保留低位，把 high 从 i128 转为 i64
            } else { // 其余情况按普通乘法计算这一位的贡献
                String weight=op(c,"select i1 "+set+", "+type+" "+k+", "+type+" 1"); // 用 select 根据条件取值，结果记作 weight
                delta=op(c,"mul "+type+" "+delta+", "+weight); // 把两项相乘，结果记作 delta
                if (d!=0) delta=op(c,"srem i64 "+delta+", "+d); // 若 d 不为零，就取 delta 除以 d 的余数
            } // 另一种情况也处理完毕
            k=product(k,k); // 按整数回绕或指定模数计算乘积
        } // 本轮处理完，更新 bit 再检查循环条件
        String adjusted; // 用 adjusted 保存这次写入后修正过的累积量
        if (d==0) { // 这里处理 d 为零的情况
            String low=op(c,"trunc i64 "+bias+" to i32"); // 只保留低位，把 bias 从 i64 转为 i32
            String x=op(c,"add i32 "+low+", "+delta); // 让 low 加上 delta
            adjusted=op(c,"zext i32 "+x+" to i64"); // 高位补零，把 x 从 i32 转为 i64
        } else { // 有模数时，修正后的值还要重新取余
            String t=op(c,"add i64 "+bias+", "+delta); // 让 bias 加上 delta
            String r=op(c,"srem i64 "+t+", "+d); // 取 t 除以 d 的余数
            String negative=op(c,"icmp slt i64 "+r+", 0"); // 判断 r 是否小于 0
            String plus=op(c,"add i64 "+r+", "+d); // 让 r 加上 d
            String residue=op(c,"select i1 "+negative+", i64 "+plus+", i64 "+r); // negative 为真时取 plus，否则取 r
            String fits=op(c,"icmp ule i32 "+now+", "+cap); // 按无符号数判断 now 是否小于等于 cap
            adjusted=op(c,"select i1 "+fits+", i64 "+residue+", i64 -1"); // 用 select 根据条件取值，结果记作 adjusted
        } // 这个分支到这里结束
        return adjusted; // 返回 adjusted，供调用者继续使用
    } // update 处理完毕

    private record Edit(int line,String base,String index) {} // 标识写入行、数组基址与下标
    private record Chain(BasicBlock tail,String bias) {} // 记录更新链末端块及其累计偏移

    private boolean inspect(List<String> lines,List<Edit> edits,Map<String,String> pointers,BasicBlock entry) { // 扫描读写，记录修改并排除不可跟踪的操作
        for (int i=0;i<lines.size();i++) { // 用 i 逐项遍历指令
            String line=lines.get(i); // 取出指令中下标为 i 的那一行
            if (line.contains("call ") || line.contains("atomic") || line.contains("alloca ") // 检查是否涉及额外的内存分配
                    || line.contains(" = phi ") || line.contains("poison") || line.contains("undef")) return false; // 返回假，表示这个条件不成立
            if (!line.startsWith("store ")) continue; // 如果这条指令不是写入，就跳过这一项
            Matcher store=WRITE32.matcher(line); // 尝试匹配整数写入
            if (!store.matches()) return false; // 如果没有匹配到整数写入，就返回假
            Matcher dest=CELL.matcher(pointers.getOrDefault(store.group(2),"")); // 尝试匹配数组单元
            if (!dest.matches() || !privateCell(entry,dest) // 检查数组单元的格式和操作数
                    || !(dest.group(3).startsWith("%") || constant(dest.group(3))!=null)) return false; // 返回假，表示这个条件不成立
            if (bases.contains(dest.group(2))) edits.add(new Edit(i,dest.group(2),dest.group(3))); // 若 bases 中有 dest 匹配出的第 2 项，就把当前结果加入 edits
        } // 本轮处理完，更新 i 再检查循环条件
        return true; // 返回真，表示这个条件成立
    } // inspect 处理完毕

    private Chain track(Map<String,BasicBlock> blocks,BasicBlock start,List<String> code, // 在写入附近插入维护步骤，串联更新块
                        List<Edit> edits,Map<String,String> names,String current,boolean initialized) { // edits 给出改写位置，names 查新名字，current 是当前累积量
        int copied=0; // 把 copied 设为 0
        BasicBlock b=start; // 把 start 作为当前的 b
        for (Edit edit:edits) { // 从 edits 中逐个取出 edit
            b.lines.addAll(code.subList(copied,edit.line)); // 把这段指令接到 b 块
            String pos=renameValues(edit.index,names); // 按新旧名字对照表改写当前用到的名字
            Matcher store=WRITE32.matcher(code.get(edit.line)); // 尝试匹配整数写入
            if (!store.matches()) throw new IllegalStateException("lost point store"); // 如果没有匹配到整数写入，就报告这里无法继续处理
            BasicBlock correct=block("change"),commit=block("commit"); // 分开处理修正累积量和真正写回数组这两步
            String offset=op(b.lines,"sub i32 "+pos+", "+lo); // 用 pos 减去 lo
            String active=op(b.lines,"icmp ult i32 "+offset+", "+(hi-lo+1)); // 按无符号数判断左边是否小于右边
            if (Math.abs(step)>1) { // 这里处理 Math.abs(step) 大于 1 的情况
                String residue=op(b.lines,"urem i32 "+offset+", "+Math.abs(step)); // 求无符号余数，结果记作 residue
                String member=op(b.lines,"icmp eq i32 "+residue+", 0"); // 判断 residue 是否等于 0
                active=op(b.lines,"and i1 "+active+", "+member); // 所有条件都成立才通过
            } // 这个分支到这里结束
            if (!initialized || d!=0) { // 这里处理还没初始化或 d 不为零的情况
                String enabled=op(b.lines,"icmp sge i64 "+current+", 0"); // 判断 current 是否大于等于 0
                active=op(b.lines,"and i1 "+active+", "+enabled); // 所有条件都成立才通过
            } // 这个分支到这里结束
            b.lines.add("br i1 "+active+", label %"+correct.name+", label %"+commit.name); // 条件为真就去 correct，否则去 commit
            String updated=update(correct.lines,current,edit.base,store.group(1),pos); // 按变化位置和递推系数更新累计偏移
            correct.lines.add("br label %"+commit.name); // 让当前块直接跳到 commit
            current=op(commit.lines,"phi i64 [ "+current+", %"+b.name+" ], [ "+updated+", %"+correct.name+" ]"); // 从到达这里的那条边取值，作为 current 的输入
            blocks.put(correct.name,correct); // 把 correct 按标签加入块表
            blocks.put(commit.name,commit); // 把 commit 按标签加入块表
            copied=edit.line; // 取出 edit.line，作为 copied
            b=commit; // 把 commit 作为当前的 b
        } // 对 edit 的处理结束，继续看下一项
        b.lines.addAll(code.subList(copied,code.size()-1)); // 把这段指令接到 b 块
        return new Chain(b,current); // 把各项信息合成 Chain 返回
    } // track 处理完毕

    boolean expand(Map<String,BasicBlock> blocks,BasicBlock exit,int stride,boolean inclusive) { // 检查控制流和可用信息，生成增量执行路径
        Integer start=constant(loop.start()),end=constant(loop.limit()); // 分别尝试把这几个操作数解析成常量，不能确定时保留 null
        BasicBlock pre=loop.before(),head=loop.head(),body=loop.body(),entry=blocks.get("entry"); // 取出原循环的入口、判断块和循环体，准备接入新路径
        if (loop.initial().size()!=2 || head.lines.size()!=4 || start==null || end==null || start<0 // 检查块的前驱和跳转关系
                || stride==0 || stride==Integer.MIN_VALUE || body.lines.size()>22 || entry==null // 排除步长为零、取绝对值会溢出以及循环体不合适的情况
                || pre.predecessors.size()!=1 // 也要检查前置块的前驱数不是一个
                || exit.predecessors.size()!=1 || exit.predecessors.get(0)!=head) return false; // 未满足 expand 的要求，交回调用者处理
        long distance=(stride>0?(long)end-start:(long)start-end)+(inclusive?1:0); // 根据前面的值计算间距
        if (distance<=0) return false; // 如果 distance 不超过 0，就放弃这次改写
        long n=(distance-1)/Math.abs(stride)+1; // 不够一整个步长的末段也要算一次，等价于向上取整
        long after=start+n*stride; // 用 start 加上 n*stride
        if (n<48 || n>Integer.MAX_VALUE || after>Integer.MAX_VALUE || after<Integer.MIN_VALUE) return false; // 检查结果是否会超出整数范围，有一项不合要求就放弃这次改写
        step=stride; count=(int)n; first=start; last=(int)(after-step); // 把 stride 作为每轮的步长
        lo=Math.min(first,last);hi=Math.max(first,last); // 取较小值，确定下界
        if (lo<0) return false; // 如果 lo 小于 0，就放弃这次改写
        BasicBlock outer=pre.predecessors.get(0); // 取出第一个前驱，检查从哪里进入当前块
        if (outer.predecessors.size()!=2 || !outer.predecessors.contains(exit) // 检查块的前驱和跳转关系
                || !terminator(exit).equals("br label %"+outer.name)) return false; // 未满足 expand 的要求，交回调用者处理
        Matcher branch=COND.matcher(terminator(outer)); // 尝试提取分支条件以及真、假两个去向
        if (!branch.matches() || !branch.group(2).equals(pre.name) || branch.group(3).equals(pre.name)) return false; // 检查条件跳转的格式和操作数，有一项不合要求就放弃这次改写
        BasicBlock from=outer.predecessors.get(outer.predecessors.get(0)==exit?1:0); // 取出对应的前驱，检查从哪里进入当前块
        if (from==outer || outer==pre || outer==head || outer==body || outer==exit || exit==pre) return false; // 检查循环头与相邻块的关系，有一项不合要求就放弃这次改写
        for (String line:outer.lines) // 逐行检查外层循环的指令
            if (line.contains("call ") || line.startsWith("store ") || line.contains("atomic")) return false; // 如果 line 中有 “call”或这条指令是写入或 line 中有 “atomic”，就放弃这次改写
        for (BasicBlock b:List.of(outer,pre,head,body,exit)) for (String line:b.lines) { // 逐个处理这几个候选项
            int at=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            if (at>0) varying.add(line.substring(0,at)); // 若 at 大于 0，就收集随循环变化的值，留给后面统一处理
        } // 对 line 的处理结束，继续看下一项
        if (!recognize(entry)) return false; // 如果 recognize 的检查未通过，就放弃这次改写
        List<Edit> prefix=new ArrayList<>(),suffix=new ArrayList<>(); // 分别记录前缀部分、suffix
        Map<String,String> sites=new LinkedHashMap<>(); // 建表记录需要改写的位置
        for (BasicBlock b:blocks.values()) for (String row:b.lines) { // 逐块逐行检查函数里的指令
            int at=row.indexOf(" = getelementptr "); // 查找“= getelementptr”首次出现的位置
            if (at>0) sites.put(row.substring(0,at),row.substring(at+3)); // 若 at 大于 0，就记下需要改写的位置
        } // 对 row 的处理结束，继续看下一项
        if (!inspect(pre.lines,prefix,sites,entry) || !inspect(exit.lines,suffix,sites,entry) // 检查数量和结构限制
                || prefix.size()+suffix.size()>4) return false; // 未满足 expand 的要求，交回调用者处理
        boolean identical=prefix.isEmpty() && suffix.isEmpty() && !varying.contains(seed); // 前后都没修改相关数组且初值不变，才可以复用整个结果
        if (!identical && (!affine || a<=0 || cap<0)) return false; // 不能直接复用时，至少要能按确定的正系数安全修正
        if (identical) d=0; // 若标记 identical 为真，就把 d 设为 0
        factor=identical?0:1; // 标记 identical 为真时取 0，否则取 1
        long k=d==0?a:a%d; // d 为零时取 a，否则取 a%d
        for (int j=count;j!=0;j>>>=1) { // 按次数的二进制位算累计倍率。每轮把倍率平方，次数右移一位
            if ((j&1)!=0) factor=product(factor,k); // 若 j&1 不为零，就按整数回绕或指定模数计算乘积
            k=product(k,k); // 按整数回绕或指定模数计算乘积
        } // 本轮处理完，更新 j 再检查循环条件
        String value=ir.fresh(),tag=ir.fresh(); // 一个名字保存计算结果，另一个记录缓存状态
        Map<String,String> values=Map.of(carry,value,loop.index(),Long.toString(after),loop.condition(),"false"); // 建立这次改写用的对照表
        for (BasicBlock b:blocks.values()) if (b!=head && b!=body) // 只查原循环外的块，看看哪里还要用它算出的值
            b.lines.replaceAll(s->renameValues(s,values)); // 按新的替换关系逐项改写 b.lines
        BasicBlock gate=block("gate"),use=block("test"),fast=block("apply"); // 入口先判断缓存状态，再决定是否走快速计算
        for (BasicBlock b:List.of(gate,use,fast)) blocks.put(b.name,b); // 逐个处理这几个新块，按名字登记到块表，把 b 按标签加入块表
        outer.lines.set(outer.lines.size()-1,renameValues(terminator(outer),Map.of("%"+pre.name,"%"+gate.name))); // 修改原指令引用的名字，保持定义和使用一致
        Chain prepared=track(blocks,gate,pre.lines,prefix,values,tag,false); // 在写入附近插入维护步骤，串联更新块
        pre.lines=new ArrayList<>(List.of(terminator(pre))); // 把整理后的指令写回 pre 块
        String basis=initialize(blocks,prepared.tail,use,prepared.bias); // 检查缓存标记，必要时扫描并计算初始贡献
        String valid=op(use.lines,"icmp sge i64 "+basis+", 0"); // 判断 basis 是否大于等于 0
        if (d!=0) { // 这里处理 d 不为零的情况
            String small=op(use.lines,"icmp ult i32 "+seed+", "+d); // 按无符号数判断 seed 是否小于 d
            valid=op(use.lines,"and i1 "+valid+", "+small); // 所有条件都成立才通过
        } // 这个分支到这里结束
        use.lines.add("br i1 "+valid+", label %"+fast.name+", label %"+pre.name); // 条件为真就去 fast，否则去 pre
        String answer=apply(fast.lines,basis); // 合并初值的影响与累计偏移，得到归约结果
        fast.lines.add("br label %"+exit.name); // 让当前块直接跳到 exit

        List<String> extra=new ArrayList<>(); // 准备存放要补充的指令
        String current=basis; // 把 basis 作为当前值
        if (d==0) { // 这里处理 d 为零的情况
            String startTerm=op(extra,"mul i32 "+seed+", "+factor); // 让 seed 乘以 factor
            String diff=op(extra,"sub i32 "+value+", "+startTerm); // 用 value 减去 startTerm
            current=op(extra,"zext i32 "+diff+" to i64"); // 高位补零，把 diff 从 i32 转为 i64
        } // 这个分支到这里结束
        List<String> code=exit.lines; // 取出 exit 中待处理的指令列表
        exit.lines=extra; // 把整理后的指令写回 exit 块
        Chain revised=track(blocks,exit,code,suffix,values,current,true); // 在写入附近插入维护步骤，串联更新块
        revised.tail.lines.add(code.get(code.size()-1)); // 向 revised.tail 块追加新指令
        current=revised.bias; // 取出 revised.bias，作为当前值
        String latch=revised.tail.name; // 取出 revised.tail 的标签名
        if (exit!=revised.tail) // exit 不等于 revised.tail 时，按新的替换关系逐项改写 outer.lines
            outer.lines.replaceAll(row->row.contains(" = phi ")? // 按新的替换关系逐项改写 outer.lines
                    row.replace(", %"+exit.name+" ]",", %"+latch+" ]"):row); // 出口改接到新块后，phi 里标明的来源块也要一起换
        exit.lines.add(0,value+" = phi i32 [ "+carry+", %"+head.name+" ], [ "+answer+", %"+fast.name+" ]"); // 把初次进入和回跳时的值合到一起
        outer.lines.add(0,tag+" = phi i64 [ -2, %"+from.name+" ], [ "+current+", %"+latch+" ]"); // 为每条来边列出对应的值，运行时只取其中一个
        return true; // 告诉调用者这次尝试成功了
    } // expand 处理完毕
} // IncrementalFold 的定义到这里结束
