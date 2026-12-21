package impl; // 把优化器放在 impl 包，方便和其他优化类共享数据

import static impl.IR.*; // 直接使用 IR 里的正则、类型和建图方法
import impl.IR.BasicBlock; // 基本块用来装一段顺序执行的指令
import impl.IR.Phi; // Phi 记录从哪条边进来就取哪个值
import impl.IR.Span; // Span 保存一个整数可能的最小值和最大值
import impl.IR.Type; // Type 描述数组元素和结构体字段的类型
import java.util.*; // 引入存指令、查名字和去重用的集合
import java.util.regex.*; // 用正则从 IR 文本中识别指令和操作数


final class Optimizer { // 总入口。每份 IR 模块用一个 Optimizer 串起各项优化
    private int nextValue; // 前端还没用到的下一个 %v 编号
    final Map<String, Type> structs; // 用结构体名查字段顺序和类型，拆字段时会用到
    Optimizer(int nextValue, Map<String, Type> structs) { // 接收前端生成 IR 时留下的编号和结构体表
        this.nextValue = nextValue; // 继续给 %v 编号，避免和原来的临时变量重名
        this.structs = structs; // 沿用前端的类型表，不必再解析一遍结构体
    } // 编号和类型信息已经接好

    String temporary() { return "%v" + nextValue++; } // 先返回当前 %v 名字，再递增编号。拆出的整数槽仍能被 SLOT 认出

    final CallOptimizer calls = new CallOptimizer(this); // 准备拆字段、内联和尾递归改写。传 this 让各个助手共用编号
    final BranchOptimizer branches = new BranchOptimizer(this); // 尝试合并分支，例如把简单的 if 改成 select
    final ControlFlow flow = new ControlFlow(this); // 传播已知值、删除无用计算、整理基本块之间的跳转
    final RangeAnalysis ranges = new RangeAnalysis(this); // 推算整数的上下界，给比较和除余优化提供依据
    final Arithmetic math = new Arithmetic(this); // 把满足条件的乘法、除法、取余改成代价较低的运算
    final LoopOptimizer loops = new LoopOptimizer(this); // 识别循环头和回边，选择展开或其他循环优化
    final Vectorizer vectors = new Vectorizer(this); // 把能并行的元素组织成四路 i32 运算
    final Recurrences recurrences = new Recurrences(this); // 尝试把多次依赖上一轮的更新合成一次计算
    final LoopRotation rotation = new LoopRotation(this); // 调整循环的首次判断和体末回跳，保留零次执行的情况

    int nextOptimized; // 给优化中新建的值和块分配编号，和前端的 %v 分开计数
    DivisorVectors divisors; // 试除循环中，一批检查多个候选除数
    GuardedScan scans; // 加速查找第一个不满足条件的位置，同时检查访问边界
    private RecursionCache cache; // 给合适的递归计算保存结果，下次参数相同时尝试复用
    MatrixLayout matrices; // 记录矩阵形状，分析按哪一维连续访问更合适
    final Map<String,Span> privateLoads=new LinkedHashMap<>(); // 记下某条读取指令的结果可能落在哪个范围
    final Map<String,Span> globalRanges=new LinkedHashMap<>(); // 记下全局数组里的元素可能取哪些值
    ScalarCalls scalarCalls; // 记录哪些函数调用可以复用，以及它们依赖哪些读取
    CompactStorage compact; // 汇总哪些数组有机会用更窄的类型存储

    String optimize(String module) { // 模块级优化入口。输入一整份 LLVM IR，输出优化后的文本
        StringBuilder output = new StringBuilder(); // 按原顺序拼接声明、函数和需要补充的定义
        Map<String, CallOptimizer.InlineFunction> candidates = new LinkedHashMap<>(); // 函数名 → 可以内联的函数体。后面遇到 call 时来这里查
        divisors=new DivisorVectors(this); // 准备批量试除需要的辅助表
        scalarCalls=new ScalarCalls(); // 为当前模块新建标量函数的分析记录
        compact=new CompactStorage(); // 单独收集这份模块里能压缩存储的数组
        CallSpecializer specializer=new CallSpecializer(scalarCalls); // 处理常量实参，让特化副本也能沿用原函数的分析信息
        cache=new RecursionCache(); // 为这份模块准备递归结果缓存
        String[] lines = module.split("\n"); // 先按行拆开，后面用同一个下标 i 读函数头和函数体
        ranges.boundGlobalArrays(lines); // 先看全模块的数组信息，后面进各个函数时就能查
        scans=new GuardedScan(this,lines); // 预先收集数组容量等信息，避免批量扫描时读过界
        matrices=new MatrixLayout(this,lines); // 先从模块文本中找矩阵定义和使用方式
        for (int i = 0; i < lines.length; i++) { // 外层按行往后读，遇到函数时一次处理完整个函数体
            output.append(lines[i]).append('\n'); // 当前行先原样输出，函数的 define 头也在这里写入
            if (!lines[i].startsWith("define ")) continue; // 如果只是声明或全局定义，就不用进函数优化
            String header = lines[i]; // 保存函数头，后面登记函数时要知道名字和形参
            scans.sentinel.enter(header); // 告诉哨兵扫描当前在分析哪个函数，避免混淆同名参数
            matrices.enter(header); // 切换到当前函数的矩阵信息
            List<String> body = new ArrayList<>(); // 单独存函数体，不包括 define 头和最后的右花括号
            while (!lines[++i].equals("}")) body.add(lines[i].trim()); // 先 ++i 跳过函数头，逐行收集指令，读到右花括号就停
            nextOptimized = 0; // 每个原函数内部的 %p6opt 编号从零开始
            body = calls.splitRecordArrays(body); // 结构体数组按字段拆开，例如点数组拆成 x 数组和 y 数组
            body = calls.splitAggregates(body); // 把能独立使用的字段拆成单独的槽，方便接下来做 SSA
            body = calls.localizeGlobals(body); // 只对符合条件的全局对象尝试局部化，减少对全局内存的依赖
            String optimized = optimizeFunction(body, false); // 第一轮传 false，先做 SSA 和基础化简，让调用关系更清楚
            List<String> expanded = calls.inlineCalls(optimized, candidates); // 读当前函数里的 call，把已经登记过的合适函数体展开到这里
            scalarCalls.register(header,expanded); // 登记当前函数的读写特点，后面判断相同调用能否只算一次
            expanded.replaceAll(specializer::rewrite); // 遍历调用点，遇到合适的常量实参就尝试换成特化版本
            specializer.register(header,expanded,nextOptimized); // 登记当前函数的特化模板，连下一个可用编号一起保存
            calls.registerInline(header, String.join("\n",expanded), candidates); // 登记可内联的函数体，让后面读到的函数有机会直接用它
            List<String> lowered=calls.loopifyTailCalls(header,expanded); // 如果递归调用后只剩返回，就尝试用参数 phi 和回跳取代递归

            if (!cache.reusableTree(header,lowered)) lowered=new LeafCalls(this).expand(header,lowered); // 不适合整棵递归树缓存时，再试着展开靠近递归终点的计算

            optimized = optimizeFunction(lowered, true); // 第二轮传 true，针对改写后的函数体重新建块，再做循环和算术优化
            String finalBody=cache.instrument(header,lowered,optimized); // 符合条件时加上查缓存、算结果、写缓存的代码
            calls.registerShortLoop(header,finalBody); // 记住符合条件的短循环函数，后面的调用者可以展开它
            output.append(finalBody).append("}\n"); // 输出最终函数体并补回右花括号
        } // 当前原函数处理完，外层 i++ 正好指向下一行
        for (CallSpecializer.Copy copy:specializer.generated()) { // 原函数全处理完后，逐个输出前面需要的特化副本
            nextOptimized=copy.fresh(); // 副本里已经有临时变量，从保存的编号接着往后用
            scans.sentinel.enter(copy.header()); // 让扫描分析使用副本自己的函数头
            matrices.enter(copy.header()); // 让矩阵分析也切换到这个副本
            output.append(copy.header()).append('\n'); // 先写特化函数的名字和形参

            output.append(optimizeFunction(copy.lines(),true)).append("}\n"); // 副本来自已整理的模板，只跑完整轮，最后补右花括号
        } // 所有特化副本都已写入
        String result=output.append(cache.definitions()).append(scalarCalls.definitions()) // 在函数后面补上缓存和标量调用用到的定义
                .append(divisors.definitions()).append(scans.definitions()).toString(); // 再补试除表和扫描用到的定义，拼成一整份 IR
        if (result.contains("call i32 @__spl_pow(")) // 检查还有没有没被展开的幂运算调用
            result=result.replace("call i32 @__spl_pow(","call i32 @p6.binary.pow(")+calls.powerHelper(); // 有剩余调用就换成二进制快速幂，并把辅助函数的实现加到末尾
        return compact.apply(result); // 最后在整个模块里统一改写能缩窄存储的数组，再返回结果
    } // 整份模块处理完毕

    private String optimizeFunction(List<String> body, boolean finish) { // 每次只优化一个函数体。finish 决定这次是否执行完整阶段
        branches.reset(); // 清空上一轮分支优化留下的临时记录
        Map<String, String> aliases = new LinkedHashMap<>(); // 替换表，例如 %v2 读到常量 10，后面就用 10 代替 %v2
        Map<String, BasicBlock> blocks = new SsaBuilder().build(body, aliases); // 按标签建块、连前驱，把局部整数读写转成 SSA 值，需要合流时生成 phi
        Map<String, Span> bounds = new LinkedHashMap<>(); // 新建本轮的值范围表，例如下标 i 可能是 0 到 99
        simplifyBranches(blocks, aliases, finish); // 先把 SSA 的替换用到指令中，再清理能简化的分支
        if (finish) { // 只有完整轮才进入下面两项，第一轮先保留循环形状
            optimizeLoops(blocks, aliases, bounds); // 识别循环，尝试减少重复计算或一次处理多项
            lowerArithmetic(blocks, aliases, bounds); // 利用刚得到的范围信息，改写乘除和取余
        } // 第一轮也会从这里接着往下走
        reuseValues(blocks, aliases, finish); // 两轮都会复用已经计算过的值，完整轮还会进一步分析内存
        if (finish) finishControlFlow(blocks, aliases, bounds); // 完整轮最后调整循环跳转、汇合边和出口
        return render(blocks); // 把基本块重新写回 IR 文本，第一轮的结果还会交给内联器
    } // 当前函数的这一轮优化结束

    private void simplifyBranches(Map<String,BasicBlock> blocks, Map<String,String> aliases, // 交替简化指令和控制流，因为删掉一条边后可能又有值能确定
            boolean finish) { // finish 为真时还可以尝试有保护的读取等更深入的改写
        flow.simplify(blocks.values(), aliases); // 先用 aliases 替换旧名字，能算出的常量直接算出来
        flow.cleanControlFlow(blocks); // 把恒真或恒假的分支改成直接跳转，删掉到不了的块
        flow.simplify(blocks.values(), aliases); // 路径少了以后，原来有多个输入的 phi 可能只剩一个值
        calls.expandPowers(blocks.values()); // 尝试把幂函数调用展开成直接计算
        flow.simplify(blocks.values(), aliases); // 展开的乘法里可能有常量或重复项，再化简一次
        flow.eliminateDead(blocks.values()); // 从输出和跳转反向找依赖，删掉没人需要的结果
        branches.collapseBranches(blocks,finish); // 尝试合并基本块，把安全的小分支换成 select
        if (finish) { // 完整轮额外尝试从已知写入中找出读取的值
            for (int pass=0;pass<3;pass++) { // 最多试三次，避免为了很少的收益一直扫描
                int count=aliases.size(); // 先记替换表里有多少项，等会儿用它检查进展
                branches.forwardLoads(blocks,aliases); // 如果之前已经知道某地址里的值，尝试省掉这次 load
                if (count==aliases.size()) break; // 没增加替换项，提前结束这个小循环
                flow.simplify(blocks.values(),aliases); // 把刚找到的替换真正应用到其他指令
                flow.eliminateDead(blocks.values()); // 删掉替换后已经没用的计算
                branches.collapseBranches(blocks,true); // 新的常量或更短的分支可能允许继续合并
            } // 这一轮读转发结束，必要时再检查一次
        } // 完整轮额外的读取优化到此结束
        flow.simplify(blocks.values(), aliases); // 统一化简合并分支后新产生的指令

        if (!branches.initializedCells.isEmpty()) branches.padUpdates(blocks); // 有已初始化的临时单元时，才需要整理对应的更新

        flow.hoistInvariants(blocks,!finish); // 两轮都把循环中不变的安全计算往外移，!finish 控制额外的布局处理
        flow.simplify(blocks.values(), aliases); // 外提后可能出现相同的表达式，再查一次
    } // 基础的值和分支化简完成

    private void optimizeLoops(Map<String,BasicBlock> blocks, Map<String,String> aliases, // 先把循环整理成容易识别的形状，再按条件选择优化
            Map<String,Span> bounds) { // 共用 bounds，让循环分析得到的上下界也能交给后面的算术优化
        branches.conditionalSteps(blocks.values()); // 把条件控制的步进整理成容易分析的更新形式
        flow.simplify(blocks.values(), aliases); // 简化步长改写后产生的表达式
        flow.eliminateDead(blocks.values()); // 删除旧步进留下的无用计算
        loops.normalizeLoopTests(blocks); // 统一循环比较的写法，便于识别下标和上界
        flow.eliminateDead(blocks.values()); // 删掉原来那套比较中不再用到的指令
        rebuildPredecessors(blocks); // 接下来要区分入口和回边，先根据最新跳转建好前驱

        LoopStorage storage=new LoopStorage(this,blocks); // 准备检查哪些反复读写的内存位置能改用循环携带的值

        for (BasicBlock h:new ArrayList<>(blocks.values())) { // 复制一份块列表再遍历，因为优化过程中可能增删块
            if (h.predecessors.size()!=2 || h.lines.size()<3 || h.lines.size()>8) continue; // 这里只尝试恰有两个前驱、长度在 3 到 8 行之间的小循环头
            Matcher br=COND.matcher(terminator(h)); // 取头块最后一条指令，试着解析条件和两个目标标签
            if (!br.matches()) continue; // 末尾不是条件跳转就换下一个块
            BasicBlock p=h.predecessors.get(h.predecessors.get(0).name.equals(br.group(2))?1:0); // 从两个前驱中选出不等于真分支目标的那个，作为候选入口
            String first=flow.firstSuccessor(h,p); // 看从这个入口第一次到达头块时能否确定走哪一边
            if (storage.promote(blocks,h,first)) rebuildPredecessors(blocks); // 若成功把内存更新提成跨轮的值，立即重新建立前驱关系
        } // 所有候选头块的存储检查结束
        Map<String,Span> indices=ranges.countedRanges(blocks); // 根据循环起点、比较和步长估算下标范围
        ranges.boundArrayLoads(blocks,indices); // 结合下标范围推算从数组中读出的值可能有多大

        matrices.ranges(blocks,privateLoads,indices); // 进一步分析矩阵中各次读取能得到的值
        bounds.putAll(privateLoads); // 把已知的读取范围并入本轮范围表
        ranges.simplifyComparisons(blocks,aliases,bounds); // 如果范围已足够判断比较结果，就直接换成真或假
        rebuildPredecessors(blocks); // 比较化简可能改变跳转，刷新前驱
        ranges.exitRanges(blocks,bounds); // 从离开循环时的条件继续收紧范围
        QuotientRuns quotients=new QuotientRuns(this); // 准备识别连续除同一个数并累加商或余数的循环
        for (BasicBlock h:blocks.values()) quotients.run(blocks,h); // 逐块尝试把连续求商改成能分组计算的形式
        for (BasicBlock h:new ArrayList<>(blocks.values())) // 遍历快照，寻找能缓存结果的重复循环
            if (blocks.containsKey(h.name) && cache.outline(blocks,h)) rebuildPredecessors(blocks); // 如果块还存在且缓存改写成功，就按新跳转重建前驱

        PeriodicRuns runs=new PeriodicRuns(this); // 准备识别按固定间隔发生特殊事件的循环
        for (BasicBlock h:new ArrayList<>(blocks.values())) // 每个候选头都要检查有没有一段重复规律
            if (runs.run(blocks,h)) rebuildPredecessors(blocks); // 能合并普通区段就改写，并刷新控制流关系
        for (BasicBlock h:new ArrayList<>(blocks.values())) // 重新取快照，这一遍找带停止条件的扫描循环
            if (scans.run(blocks,h)) rebuildPredecessors(blocks); // 扫描改成批量检查后，重新记录每个块从哪里来

        loops.transformLoops(blocks,bounds,true); // 第一次传 true，趁写入还是标量时优先找稀疏结果和重复写
        loops.transformLoops(blocks,bounds,false); // 第二次传 false，再试增量维护、极值复用、向量化和展开等
        loops.peelDivisorLoops(blocks); // 单独处理逐个尝试除数的循环，保留原来的停止条件
    } // 循环阶段结束，后面还能利用推出来的范围

    private void lowerArithmetic(Map<String,BasicBlock> blocks, Map<String,String> aliases, // 继续改写算术表达式，重点减少重复的除法和取余
            Map<String,Span> bounds) { // bounds 提供每个值可能达到的上下界
        flow.cleanControlFlow(blocks); // 清掉循环改写后不再能到达的路径
        flow.simplify(blocks.values(), aliases); // 将已知值传到新的指令里
        flow.cleanControlFlow(blocks); // 新的常量比较可能让另一条路径也变得不可达
        math.remainderTests(blocks.values()); // 只需判断能否整除时，尝试省掉完整的求余运算
        flow.eliminateDead(blocks.values()); // 去掉被替换后没人用的求余结果
        ranges.inferBounds(blocks.values(),bounds); // 沿着各条指令推算结果范围
        if (ranges.boundPhiChains(blocks.values(),bounds)) ranges.inferBounds(blocks.values(),bounds); // 如果 phi 链上的界又缩小了，就把更精确的范围再传播一遍

        math.combineRemainders(blocks.values(),bounds); // 查找可以合并的连续取余，先确认中间值的范围安全
        math.oneCorrection(blocks.values(),bounds); // 尝试合并同一模数下反复加法和取余的修正步骤
        ranges.refineArithmetic(blocks,bounds); // 根据前面的改写进一步收紧算术结果的上下界

        math.lowerConstantDivision(blocks.values(),bounds); // 已知除数时，尝试用比较、乘法和移位等代替通用除余
        math.composeMaskedValues(blocks.values()); // 若只关心低几位，尝试合并多次掩码和算术运算
        math.reduceConstantMultiplication(blocks.values()); // 例如把乘 9 改成左移 3 位再加原数
        flow.simplify(blocks.values(), aliases); // 化简刚生成的算术指令
        ConditionalReads reads=new ConditionalReads(this); // 准备把依赖特定条件的读取拆回相应路径
        boolean split=false; // 先假设没有成功拆分，用来决定最后是否需要清理
        rebuildPredecessors(blocks); // 拆分时要知道每条来边，先重建前驱
        for (BasicBlock join:new ArrayList<>(blocks.values())) { // 对汇合块的快照逐个尝试，改图时不影响正在遍历的列表
            if (blocks.containsKey(join.name) && reads.split(blocks,join)) { // 只处理还存在的块，条件允许才把读取按来边拆开
                rebuildPredecessors(blocks); // 一旦拆开就更新边，避免下一个块用到旧信息
                split=true; // 记住至少有一次拆分成功
            } // 当前汇合块改写完成
        } // 所有候选汇合块检查完毕
        if (split) { // 只有控制流确实改过时才做下面的额外清理
            flow.eliminateDead(blocks.values()); // 删掉原路径中已被替代的计算
            flow.simplify(blocks.values(),aliases); // 化简拆分得到的新指令
        } // 拆分后的清理完成
    } // 算术和条件读取处理完毕

    private void reuseValues(Map<String,BasicBlock> blocks, Map<String,String> aliases, // 查找重复表达式或可以直接复用的内存值
            boolean finish) { // 两轮共用这个方法，finish 决定读取分析的深度
        flow.eliminateCommonExpressions(blocks, aliases); // 根据支配关系复用一定已经算过的表达式
        if (!finish) branches.forwardLoads(blocks,aliases); // 第一轮先做较简单的读转发
        flow.simplify(blocks.values(), aliases); // 应用刚记入 aliases 的替换
        if (finish) { // 完整轮再仔细检查内存里的值有没有被其他写入改掉
            MemoryFlow memory=new MemoryFlow(blocks.values()); // 收集地址、读取和写入之间的关系
            memory.across(blocks.values(),aliases); // 从前驱块查找沿不同路径到达这里的值
            memory.forward(blocks.values(),aliases); // 再按块内的指令顺序复用没有失效的读取
            flow.simplify(blocks.values(),aliases); // 把被替换的 load 结果代入后续指令
        } // 完整轮的访存分析结束
        flow.eliminateDead(blocks.values()); // 删除复用之后多出来的旧计算
    } // 值复用阶段结束

    private void finishControlFlow(Map<String,BasicBlock> blocks, Map<String,String> aliases, // 完整轮收尾，整理循环、分支和出口的跳转关系
            Map<String,Span> bounds) { // 继续沿用当前函数推算出的值范围
        rebuildPredecessors(blocks); // 下面的优化都要看从哪条边进入，先刷新前驱
        ranges.useEdgeConstants(blocks); // 只在某条边上能确定变量值时，就在对应路径使用该常量

        for (BasicBlock head:new ArrayList<>(blocks.values())) // 遍历快照，检查哪些循环在寻找首个停止元素
            if (blocks.containsKey(head.name) && scans.sentinel.run(blocks,head,compact,bounds)) rebuildPredecessors(blocks); // 若容量和退出条件允许，就批量查找并修复前驱

        for (BasicBlock head:new ArrayList<>(blocks.values())) // 再取一份快照，检查有条件写入的循环
            if (blocks.containsKey(head.name) && rotation.foldGuardedStore(blocks,head)) rebuildPredecessors(blocks); // 能把受保护的写入和循环判断合并时，重建前驱
        rotation.rotateLoops(blocks); // 保留首次检查，把后续判断移到体末，尽量减少回跳
        flow.simplify(blocks.values(),aliases); // 简化新入口和回边上的值
        flow.cleanControlFlow(blocks); // 清掉不再需要的路径，修正 phi 输入
        flow.eliminateDead(blocks.values()); // 去掉失去用途的指令
        flow.fusePhiEdges(blocks); // 尝试绕过只负责 phi 合流和跳转的中间块
        rebuildPredecessors(blocks); // 合并完再按新的跳转目标建边
        flow.specializeEntry(blocks); // 根据入口已知的条件简化首次执行路径
        flow.threadStops(blocks); // 如果已知某条边会结束，就尝试直接跳到停止位置

        if (!branches.discardSlots.isEmpty()) { // 有用来接收无效写入的临时槽时才需要再整理
            branches.colocateScratch(blocks); // 在安全的前提下让这些临时槽共用存储
            flow.eliminateDead(blocks.values()); // 删掉不再使用的临时地址等计算
        } // 临时存储整理完成

        flow.groupLoadedSums(blocks.values()); // 把连续读取后的长加法链改成分组相加，减少串行等待

        for (BasicBlock block:blocks.values()) // 遍历每个基本块，最后检查一次剩下的函数调用
            block.lines.replaceAll(line->scalarCalls.reuse(line,bounds)); // 根据实参和值域尝试复用已分析过的标量调用
        calls.insertShortLoops(blocks); // 在合适的调用点插入先前登记的短循环
    } // 完整轮的控制流收尾结束

    private String render(Map<String,BasicBlock> blocks) { // 把基本块对象重新拼成一段 LLVM IR 函数体
        StringBuilder output = new StringBuilder(); // 准备顺序追加标签和指令
        for (BasicBlock block : blocks.values()) { // 按块表中的顺序输出，保留已经安排好的块布局
            output.append(block.name).append(":\n"); // 写标签、冒号和换行，例如 b0:
            for (String line : block.lines) output.append("  ").append(line).append('\n'); // 每条指令加两个空格的缩进，写完就换行
        } // 当前块的标签和指令已经输出
        return output.toString(); // 只返回函数体，函数头和右花括号由 optimize 补上
    } // 函数体转回文本

    String fresh() { return "%p6opt" + nextOptimized++; } // 每次给优化器分配一个不重名的 %p6opt 临时值

    String emit(List<String> lines, String rhs) { // 在指定列表中生成一条有结果的 IR 指令
        String name = fresh(); // 先申请一个新的结果名
        lines.add(name + " = " + rhs); // 按“名字 = 右侧表达式”的格式追加指令
        return name; // 把新名字交给下一条指令当操作数
    } // 当前指令生成完毕

} // Optimizer 的调度逻辑结束，下面是同文件中的 SSA 构建器


final class SsaBuilder { // 把可提升的局部 i32 变量从反复读写内存改成直接使用 SSA 值
    private int nextPhi; // 每生成一个 phi 就用一个新编号

    Map<String, BasicBlock> build(List<String> body, Map<String, String> aliases) { // 输入函数体和替换表，返回按标签组织好的基本块
        Map<String, BasicBlock> blocks = new LinkedHashMap<>(); // 块名 → 基本块对象，保留读入顺序
        Set<String> slots = new LinkedHashSet<>(); // 记录可以提升的局部整数槽，例如 %v0 = alloca i32 里的 %v0
        BasicBlock current = null; // 还没读到第一个标签，所以当前没有块
        for (String line : body) { // 第一遍按行找标签和局部变量槽
            if (line.endsWith(":")) { // 以冒号结尾就是新块的标签
                current = new BasicBlock(line.substring(0, line.length() - 1)); // 去掉末尾冒号，用剩下的名字创建基本块
                blocks.put(current.name, current); // 登记到块表，后面可以按跳转标签找到它
            } else { // 普通指令归到最近读到的标签下面
                current.lines.add(line); // 先按原顺序保存这条指令
                Matcher slot = SLOT.matcher(line); // 检查是否是本编译器生成的局部整数分配指令
                if (slot.matches()) slots.add(slot.group(1)); // 匹配成功就记住槽名，后面只消除这些槽的读写
            } // 这一行的归属已经确定
        } // 第一遍完成，所有块和槽都已登记
        rebuildPredecessors(blocks); // 从块末跳转反推前驱，知道每个块能从哪里进来
        for (BasicBlock block : blocks.values()) { // 第二遍先给每个块找末次写入，循环头可能需要后面回边块的值
            for (String line : block.lines) { // 在当前块里按原顺序检查每条指令
                Matcher store = STORE.matcher(line); // 匹配 store，取出写入的值和目标槽
                if (store.matches() && slots.contains(store.group(2))) // 只关心写到前面已登记的局部槽的 store
                    block.finalValues.put(store.group(2), store.group(1)); // 槽名 → 写入值。同一槽重复 put，最后留下的就是末次写入
            } // 当前块的末次写入已记录
        } // 第二遍完成，可以查询任意前驱的末次写入
        for (BasicBlock block : blocks.values()) { // 第三遍真正消除局部槽的 alloca、store 和 load
            Map<String, String> values = new LinkedHashMap<>(); // 每换一个块都清空这张表，只记当前指令之前写过的值
            List<String> kept = new ArrayList<>(); // 新列表只放优化后还要执行的指令
            for (String line : block.lines) { // 按程序顺序处理，保证先读后写时不会错用后面的值
                if (SLOT.matcher(line).matches()) continue; // 这个槽将用 SSA 值代替，不再保留内存分配
                Matcher store = STORE.matcher(line); // 检查是不是一次写入
                if (store.matches() && slots.contains(store.group(2))) { // 写入目标是可提升的局部槽时才进入
                    values.put(store.group(2), store.group(1)); // 更新当前槽的最新值，让本块后面的读取直接来查
                    continue; // 已经记住写入值，不再保留这条 store
                } // 可提升槽的写入已经处理
                Matcher load = LOAD.matcher(line); // 再检查是不是从某个槽读取值
                if (load.matches() && slots.contains(load.group(2))) { // 只处理目标在 slots 中的读取，普通数组读取继续保留
                    String slot = load.group(2); // 取出被读取的槽名，注意它和 load 左边的结果名不同
                    String value = values.containsKey(slot) ? values.get(slot) : entryValue(block, slot); // 本块之前写过就取最新值，没写过就问入口处是什么值
                    aliases.put(load.group(1), value); // 登记 load 结果名 → 实际值，稍后 simplify 再替换使用处
                    continue; // 替换关系已经记下，不需要保留这条 load
                } // 可提升槽的读取已经处理
                kept.add(line); // 其他指令原样留下，包括仍有作用的调用和跳转
            } // 当前块的每条指令都检查过了
            block.lines = kept; // 用保留下来的指令替换旧列表
        } // 第三遍完成，旧名字的使用位置还要靠 aliases 替换
        for (BasicBlock block : blocks.values()) { // 第四遍按块把新建的 phi 放回指令列表
            List<String> lines = new ArrayList<>(); // 为当前块准备一个新列表，确保 phi 排在最前面
            for (Phi phi : block.phis) lines.add(phi.render()); // 把每个 phi 的来源和值写成 LLVM 指令文本
            lines.addAll(block.lines); // 在 phi 后面接上刚才保留的普通指令
            block.lines = lines; // 将新顺序写回当前基本块
        } // 所有基本块都已补好 phi
        return blocks; // 返回块表，aliases 也已经在构建过程中填好
    } // 本轮 SSA 建块结束

    private String entryValue(BasicBlock block, String slot) { // 求刚进入这个块时，指定局部槽应该取哪个值
        if (block.entryValues.containsKey(slot)) return block.entryValues.get(slot); // 以前问过就直接取缓存，沿回边再次到达这里也能停下
        if (block.predecessors.isEmpty()) { // 没有前驱，也就没有更早的块能提供这个值
            block.entryValues.put(slot, "undef"); // 记为未定义，以后再次查询不用重复处理
            return "undef"; // 未初始化的值用 undef 表示，不能擅自假设为 0
        } // 没有前驱的情况处理完毕
        Phi phi = new Phi("%p6phi" + nextPhi++); // 先申请一个 phi 名字，稍后再逐个补上来源

        block.entryValues.put(slot, phi.name); // 递归之前就缓存名字，避免 b0 问 b1、b1 又反复问 b0
        block.phis.add(phi); // 暂存这个 phi，等第四遍统一写到块头
        for (BasicBlock predecessor : block.predecessors) { // 每个前驱对应 phi 中的一条输入
            String value = predecessor.finalValues.containsKey(slot) // 检查这个前驱在离开之前有没有写过当前槽
                    ? predecessor.finalValues.get(slot) : entryValue(predecessor, slot); // 有就拿末次写入，没有就继续向前问它的入口值
            phi.inputs.put(predecessor.name, value); // 把前驱标签和值配对，例如从 b0 来时选 10
        } // 所有来边都已补齐
        return phi.name; // 返回合流后的名字，调用者以后用它替代原 load 结果
    } // 这个块的入口值已经确定并缓存

} // SsaBuilder 的建块和局部变量提升逻辑结束
