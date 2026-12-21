package impl; // 和其他优化类放在同一个包，方便共享类和方法

import java.util.*; // 引入存指令、查名字和去重用的集合
import java.util.regex.*; // 用正则从 IR 文本中提取操作数和标签
import static impl.IR.*; // 直接使用 IR 里的类型、指令匹配规则和图操作


final class BranchOptimizer { // 尝试合并分支，前提是不让原本跳过的路径多出危险操作或副作用
    private final Optimizer ir; // 保存共享的优化器，生成临时名和调用其他优化时用它
    BranchOptimizer(Optimizer ir) { this.ir = ir; } // 和 Optimizer 共用同一套临时编号，合并分支时不会把名字用重

    boolean speculatable(BasicBlock b) { // 如果两边都提前算，原来没走的那一边会不会出问题
        if (b.predecessors.size() != 1 || b.lines.size() > 16) return false; // 分支要只有一个入口，连末尾跳转算在内最多 16 行
        for (String line : b.lines.subList(0,b.lines.size()-1)) { // 最后一条是跳转或返回，先只检查前面的计算能不能提前执行
            int at = line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            if (at < 0) return false; // 没有等号可能是 store 等操作，不能当作普通计算随意提前
            String rhs = line.substring(at + 3); // 跳过等号和空格，只保留右侧的计算内容
            if (!safeArithmetic(rhs)) return false; // 像除数可能为零这样的计算，不能直接拿到判断之前
        } // 对 line 的处理结束，继续看下一项
        return true; // 整个块都检查过了，前面的计算可以安全地提前执行
    } // speculatable 处理完毕

    private List<String> guardedArithmetic(BasicBlock arm,String flag,boolean left,boolean allow,ProvenRead witness) { // 直接提前不安全时，试着给未选中的那一侧换安全地址或安全除数
        if (arm.predecessors.size()!=1 || arm.lines.size()>16) return null; // 其他地方也能跳进来，或分支过长，就不尝试这套改写
        List<String> out=new ArrayList<>(); // 准备存放新生成的指令
        Map<String,String> nonzero=new LinkedHashMap<>(); // 用原除数查保护过的除数，同一个变量只需要生成一次 select
        for (String line:arm.lines.subList(0,arm.lines.size()-1)) { // 逐行检查计算部分，最后一条跳转单独处理
            int eq=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            if (eq<0) return null; // 发现没有结果名的操作，这种方法无法为它添加保护
            String rhs=line.substring(eq+3); // 跳过等号和空格，只保留右侧的计算内容
            if (safeArithmetic(rhs)) { out.add(line); continue; } // 普通安全运算可以直接搬出来。读内存和除法还需要额外检查
            Matcher read=READ32.matcher(line); // 尝试匹配整数读取
            if (allow && read.matches() && witness.permits(arm,read.group(2))) { // 如果已能证明这个地址提前读也安全，就不必另找备用地址
                if (witness.slowFeedback(arm)) return null; // 提前读会拉长每轮等上一轮的计算过程，这里放弃合并
                out.add(line); // 原地址已经通过检查，可以直接保留这次读取
                continue; // 这次读取已处理完，继续看下一条
            } // 这个分支到这里结束
            if (allow && read.matches() && witness.feedsDivisions(arm)) return null; // 读取结果还会用于后面的除法时，这里不再尝试替换地址
            if (allow && read.matches()) { // 允许加保护时，尝试给还不能直接提前的读取找个备用地址
                String ptr=read.group(2),safe=witness.substitute(arm,ptr); // 先取原地址，再找一条分支不执行时能安全读取的备用地址
                if (safe==null) return null; // 找不到安全的备用地址就保留原分支
                String chosen=ir.emit(out,"select i1 "+flag+", ptr "+(left?ptr:safe)+", ptr "+(left?safe:ptr)); // 原来不走这条分支时，改选已知能安全读取的地址，防止引入越界读取
                out.add(read.group(1)+" = load i32, ptr "+chosen); // 从选中的安全地址读取，仍用原来的结果名接收
                continue; // 跳过本轮剩下的代码，继续下一轮
            } // 这个分支到这里结束
            Matcher op=BINARY.matcher(rhs); // 按整数二元运算的格式匹配，提取运算符和左右两项
            if (!allow || arm.lines.size()>5 || !op.matches() // 只有允许额外保护、分支够短、又能匹配二元运算才继续
                    || !(op.group(1).equals("sdiv") || op.group(1).equals("srem")) || !op.group(3).startsWith("%")) // 这里只额外处理除数为变量的整数除法或取余
                return null; // 不符合上面的限制，就把决定权交还调用方
            String guard=nonzero.computeIfAbsent(op.group(3),d->ir.emit(out, // 不走这一侧时把除数换成 1，避免把本来不会执行的除零提前执行
                    "select i1 "+flag+", i32 "+(left?d:"1")+", i32 "+(left?"1":d))); // 条件选中这一侧才用真正的除数，另一侧用 1
            out.add(line.substring(0,eq)+" = "+op.group(1)+" i32 "+op.group(2)+", "+guard); // 保留运算符、被除数和结果名，只换掉可能有风险的除数
        } // 对 line 的处理结束，继续看下一项
        return out; // 返回处理后的指令列表，供调用者合并这条分支
    } // guardedArithmetic 处理完毕

    private void absorb(Map<String,BasicBlock> blocks, BasicBlock b, BasicBlock child, List<String> tail) { // 把后继指令并入当前块并修正 phi 来源
        b.lines.remove(b.lines.size()-1); // 去掉原来通往子块的跳转，再把准备好的指令接在后面
        b.lines.addAll(tail); // 把准备好的后继指令接到当前块末尾
        for (String succ : successors(b)) { // 子块合并后，后继 phi 里原来写的来源块也要改名
            List<String> lines = blocks.get(succ).lines; // 取出这个后继块的指令，准备修改开头的 phi
            for (int i=0; i<lines.size() && lines.get(i).contains(" = phi "); i++) // 只遍历后继块开头的 phi，遇到普通指令就停
                lines.set(i, lines.get(i).replace(", %" + child.name + " ]", ", %" + b.name + " ]")); // 原来写着从 child 来的那一项，现在改为从 b 来
        } // 对 succ 的处理结束，继续看下一项
        blocks.remove(child.name); // child 的指令已合并进 b，块表里可以移除 child
    } // absorb 处理完毕

    private Map<String,String> knownMemory(BasicBlock block, Map<String,String> initial, Map<String,String> aliases) { // 顺着指令记住每个地址里已知的值，后面再读时看看能否直接复用
        Map<String,String> known = new LinkedHashMap<>(initial); // 从前驱传来的记录复制一份，当前块的修改只影响这份副本
        for (String line : block.lines) { // 逐行检查当前块的指令
            if (line.contains(" = call ") || line.startsWith("store ")) { // 调用或写入都可能改变内存，以前记的值可能过期
                known.clear(); // 先清空旧记录，避免把修改前读出的值当成新值
                Matcher write=WRITE32.matcher(line); // 尝试匹配整数写入
                if (write.matches()) known.put(write.group(2),write.group(1)); // 明确往某个地址写了一个整数，就记下它现在的值
                continue; // 写入和调用已经处理过，不再把这条指令当作 load 匹配
            } // 这个分支到这里结束
            Matcher read=READ32.matcher(line); // 尝试匹配整数读取
            if (!read.matches()) continue; // 只有读取指令才需要查找上次读到的结果
            String earlier=known.putIfAbsent(read.group(2),read.group(1)); // 第一次读就记下结果名，以前读写过同一地址则取出旧记录
            if (earlier!=null && aliases!=null && !earlier.equals(read.group(1))) // 已知旧值、允许登记替换且两个名字不同时，才需要记录
                aliases.put(read.group(1),earlier); // 把这次 load 的结果指向之前已知的值，后续使用处可直接替换
        } // 对 line 的处理结束，继续看下一项
        return known; // 返回到达本块末尾时，各个地址上仍然确定的值
    } // knownMemory 处理完毕

    void forwardLoads(Map<String,BasicBlock> blocks, Map<String,String> aliases) { // 前面读过或写过相同地址，且中途没有干扰，就省去再次读取
        Map<String,Map<String,String>> exit=new LinkedHashMap<>(); // 按块名保存离开该块时仍然有效的内存记录
        for (BasicBlock b:blocks.values()) { // 逐块检查有没有上游已知的值可以替代本块读取
            Map<String,String> start=b.predecessors.size()==1 // 只有一个前驱时，才能直接把它的记录当成本块的起点
                    ? exit.getOrDefault(b.predecessors.get(0).name,Map.of()) : Map.of(); // 只有一个前驱时才沿用它的记录，否则从空表开始
            exit.put(b.name,knownMemory(b,start,aliases)); // 用起始记录扫描本块，保存离开时的结果，留给后继使用
        } // 对 b 的处理结束，继续看下一项
    } // forwardLoads 处理完毕

    private void factorBranchPrefix(Map<String,BasicBlock> blocks, BasicBlock parent, BasicBlock yes, BasicBlock no) { // 提取两个分支开头可共享的指令
        if (yes.predecessors.size()!=1 || no.predecessors.size()!=1) return; // 两边都只能从当前块进来，才能把共同计算移到当前块里
        Map<String,String> rename=new LinkedHashMap<>(); // 建表记录新旧名字的对应关系
        while (yes.lines.size()>1 && no.lines.size()>1) { // 只要两边除了跳转还各有指令，就继续比较第一条
            String a=yes.lines.get(0), b=no.lines.get(0); // 分别取出真分支和假分支的第一条指令
            int i=a.indexOf(" = "), j=b.indexOf(" = "); // 在两条指令里分别定位等号，以便比较右侧计算
            if (i<0 || j<0) break; // 任一条没有定义结果就停止，不能照搬这一步
            String rhs=a.substring(i+3); // 跳过等号和空格，只保留右侧的计算内容
            if (!reusable(rhs) && !rhs.startsWith("load i32, ptr ")) break; // 只提取可复用的计算或者两边相同的整数读取
            if (!rhs.equals(renameValues(b.substring(j+3),rename))) break; // 换名后计算仍不相同，就已经走出了公共前缀
            rename.put(b.substring(0,j),a.substring(0,i)); // 合并后只保留真分支的名字，假分支对同一值的引用都要换名
            parent.lines.add(parent.lines.size()-1,yes.lines.remove(0)); // 把真分支第一条移到父块的跳转之前，两条路都会执行它
            no.lines.remove(0); // 假分支第一条和它重复，直接删掉
        } // 重新检查循环条件，决定是否继续
        if (rename.isEmpty()) return; // 没找到共同的开头，就不需要在其他块里换名
        for (BasicBlock block:blocks.values()) // 合并结果后，把其他块里对旧名字的引用也更新掉
            block.lines.replaceAll(line->renameValues(line,rename)); // 按新的替换关系逐项改写 block.lines
    } // factorBranchPrefix 处理完毕

    private int storeSuffix(BasicBlock b) { // 统计终结指令前连续的整数写入
        int n=b.lines.size()-1; // n 先指向最后的跳转，从它前面一条开始往回看
        while (n>0 && WRITE32.matcher(b.lines.get(n-1)).matches()) n--; // 只要前一条仍是整数写入，就把这段连续写入的起点往前移
        return b.lines.size()-1-n; // 除去最后的跳转和前面的普通指令，剩下的就是连续写入数
    } // storeSuffix 处理完毕

    private String scratch; // 记录备用写入地址，条件不成立时不能真的改原对象
    final Set<String> discardSlots=new HashSet<>(); // 用集合记录接收无效写入的临时槽
    final Set<String> initializedCells=new HashSet<>(); // 用集合记录已经初始化的单元
    private final Set<String> padOnly=new HashSet<>(); // 用集合记录只需补齐的单元

    void reset() { // 清空上一轮使用的临时槽和初始化信息
        discardSlots.clear(); // 清空接收无效写入的临时槽，避免沿用上次的记录
        initializedCells.clear(); // 清空已经初始化的单元，避免沿用上次的记录
        padOnly.clear(); // 清空只需补齐的单元，避免沿用上次的记录
    } // reset 处理完毕

    private void sinkStores(BasicBlock block) { // 在不改变依赖时把写入移向块尾
        List<String> stores=new ArrayList<>(), other=new ArrayList<>(); // 一个列表收集写入指令，另一个保留其他指令的顺序
        for (String line:block.lines.subList(0,block.lines.size()-1)) { // 逐行检查计算部分，最后一条跳转单独处理
            if (WRITE32.matcher(line).matches()) {stores.add(line);continue;} // 匹配到整数写入时，把当前项加入写内存的指令，跳到下一轮
            int eq=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            if (!stores.isEmpty() && (eq<0 || !safeArithmetic(line.substring(eq+3)))) return; // 已经遇到写入后，只有安全的计算才能越过它，否则保留原顺序
            other.add(line); // 把这条非写入指令放进另一个列表
        } // 对 line 的处理结束，继续看下一项
        if (stores.isEmpty()) return; // 如果写内存的指令为空，就提前返回
        other.addAll(stores); // 将写内存的指令一起加入 other
        other.add(terminator(block)); // 把当前块的末行加入 other
        block.lines=other; // 把整理后的指令写回 block 块
    } // sinkStores 处理完毕

    private boolean coalesceReads(BasicBlock parent, BasicBlock yes, BasicBlock no, String cond, String target) { // 先选择安全地址，再合并两侧的读取
        List<String> lines=new ArrayList<>(), addresses=new ArrayList<>(), values=new ArrayList<>(); // 分别记录指令文本、地址及其来源、当前可用的值
        for (BasicBlock branch:List.of(yes,no)) { // 逐个处理这几个候选项
            String loaded=null; // 先用 null 表示 loaded 还没确定
            for (String line:branch.lines.subList(0,branch.lines.size()-2)) { // 逐行检查这一段指令
                Matcher read=READ32.matcher(line); // 尝试匹配整数读取
                if (read.matches()) { // 匹配到整数读取，接着检查它的操作数
                    if (loaded!=null) return false; // 如果 loaded 已经有值，就放弃这次改写
                    loaded=read.group(1); // 从匹配结果中取出读出的结果名
                    values.add(loaded); // 把 loaded 加入 values
                    addresses.add(read.group(2)); // 把读取地址加入 addresses
                    continue; // 跳过本轮剩下的代码，继续下一轮
                } // 这一类指令的匹配处理完成
                int eq=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
                if (eq<0 || !safeArithmetic(line.substring(eq+3))) return false; // 如果这行没有定义新值或算术操作不能直接提前执行，就放弃这次改写
                if (loaded!=null) { // 这里处理 loaded 已经有值的情况
                    Matcher use=REGISTER.matcher(line); // 准备找出这段文字里所有以 % 开头的名字
                    while (use.find()) if (use.group().equals(loaded)) return false; // 在这条指令里继续查找寄存器名
                } // 这个分支到这里结束
                lines.add(line); // 把这条指令原样加入新列表
            } // 对 line 的处理结束，继续看下一项
            Matcher write=WRITE32.matcher(branch.lines.get(branch.lines.size()-2)); // 尝试匹配整数写入
            if (loaded==null || !write.matches() || !write.group(1).equals(loaded)) return false; // 如果 loaded 还没确定或没有匹配到整数写入或写入值与 loaded 不同，就放弃这次改写
        } // 对 branch 的处理结束，继续看下一项
        String at=ir.emit(lines,"select i1 "+cond+", ptr "+addresses.get(0)+", ptr "+addresses.get(1)); // 用 select 根据条件取值，结果记作 at
        lines.add(values.get(0)+" = load i32, ptr "+at); // 从 at 指向的位置读出保存的值
        lines.add(values.get(1)+" = add i32 "+values.get(0)+", 0"); // 加零让值保持不变，同时保留原来的结果名
        lines.add("store i32 "+values.get(0)+", ptr "+target); // 把这次更新的结果写回目标地址
        parent.lines.addAll(parent.lines.size()-1,lines); // 把这段指令接到 parent 块
        yes.lines.subList(0,yes.lines.size()-1).clear(); // 清空 yes.lines.subList(0,yes.lines.size()-1)，避免沿用上次的记录
        no.lines.subList(0,no.lines.size()-1).clear(); // 清空 no.lines.subList(0,no.lines.size()-1)，避免沿用上次的记录
        return true; // 告诉调用者这次尝试成功了
    } // coalesceReads 处理完毕

    private boolean mergeReadUpdate(Map<String,BasicBlock> blocks,BasicBlock parent,BasicBlock yes,BasicBlock no, // 识别一侧读取并更新、另一侧空闲的分支
                                    String cond) { // cond 决定哪条路径执行这次读后更新
        boolean left=no.lines.size()==1; // 判断假分支的指令正好有 1 条
        BasicBlock active=left?yes:no, idle=left?no:yes; // 区分会更新数据的分支和跳过更新的分支
        if (idle.lines.size()!=1 || active.lines.size()<3 || active.lines.size()>9 // 检查块的前驱和跳转关系
                || active.predecessors.size()!=1 || idle.predecessors.size()!=1 // 两侧都只能从同一个地方进来，才适合合并
                || !terminator(idle).startsWith("br label %") || !terminator(active).equals(terminator(idle))) return false; // 未满足 mergeReadUpdate 的要求，交回调用者处理
        Matcher write=WRITE32.matcher(active.lines.get(active.lines.size()-2)); // 尝试匹配整数写入
        if (!write.matches()) return false; // 如果没有匹配到整数写入，就放弃这次改写
        BasicBlock join=blocks.get(terminator(idle).substring(10)); // 按跳转目标找汇合块
        if (join==parent || join==active || join==idle || join.predecessors.size()!=2) return false; // 检查块的前驱和跳转关系，有一项不合要求就放弃这次改写
        String p=write.group(2), old=null, address=null; // 取出写入目标，再找该地址的旧值和计算地址的指令
        List<String> code=new ArrayList<>(active.lines.subList(0,active.lines.size()-2)); // 把选中的这一段复制出来，单独改写
        for (String line:code) { // 逐行扫描这段指令
            Matcher read=READ32.matcher(line); // 尝试匹配整数读取
            if (read.matches() && read.group(2).equals(p) && old==null) {old=read.group(1);continue;} // 这里处理匹配到整数读取且读取地址与 p 相同且 old 还没确定的情况
            int eq=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            if (eq<0 || !safeArithmetic(line.substring(eq+3))) return false; // 如果这行没有定义新值或算术操作不能直接提前执行，就放弃这次改写
            if (line.startsWith(p+" = getelementptr ")) address=line.substring(eq+3); // 检查指针及访问位置，符合条件时跳过等号和空格，只保留右侧的计算内容
        } // 对 line 的处理结束，继续看下一项
        if (old==null) return false; // old 还没确定时，放弃这次改写
        String equivalent=null; // 先用 null 表示 equivalent 还没确定
        for (int j=0;j<join.lines.size();j++) { // 用 j 逐项遍历汇合块的指令
            String line=join.lines.get(j); // 取出汇合块的指令中下标为 j 的那一行
            Matcher later=READ32.matcher(line); // 尝试匹配整数读取
            if (later.matches() && (later.group(2).equals(p) || later.group(2).equals(equivalent))) { // 检查整数读取的格式和操作数
                String chosen=ir.emit(code,"select i1 "+cond+", i32 " // 用 select 根据条件取值，结果记作 chosen
                        +(left?write.group(1):old)+", i32 "+(left?old:write.group(1))); // 只有原条件允许更新时才取新值，否则保留旧值
                code.add("store i32 "+chosen+", ptr "+p); // 把这次更新的结果写回目标地址
                join.lines.set(j,later.group(1)+" = add i32 "+chosen+", 0"); // 加零让值保持不变，同时保留原来的结果名
                parent.lines.addAll(parent.lines.size()-1,code); // 把这段指令接到 parent 块
                active.lines.subList(0,active.lines.size()-1).clear(); // 清掉准备替换的计算，暂时保留最后一条跳转
                return true; // 告诉调用者这次尝试成功了
            } // 上面的情况会直接返回，其余情况继续往下判断
            int eq=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            if (eq<0 || !safeArithmetic(line.substring(eq+3))) return false; // 如果这行没有定义新值或算术操作不能直接提前执行，就放弃这次改写
            if (line.substring(eq+3).equals(address)) equivalent=line.substring(0,eq); // 若前面已经计算过同一个地址，就记下可复用的结果名
        } // 本轮处理完，更新 j 再检查循环条件
        return false; // 未满足 mergeReadUpdate 的要求，交回调用者处理
    } // mergeReadUpdate 处理完毕

    private boolean frequentUpdate(BasicBlock parent,String flag,boolean activeTrue,BasicBlock active) { // 根据比较和取余模式估计更新是否常发生
        for (String s:parent.lines) if (s.startsWith(flag+" = icmp ")) { // 逐行检查上级块的指令
            Matcher cmp=COMPARE.matcher(s.substring(flag.length()+3)); // 尝试提取比较方式和左右两个操作数
            if (!cmp.matches() || !cmp.group(1).startsWith("s")) return false; // 如果没有匹配到整数比较或 cmp.group(1) 不以“s”开头，就放弃这次改写
            boolean left=constant(cmp.group(3))!=null; // 判断解析出的整数已经有值
            Integer c=constant(cmp.group(left?3:2)); // 检查 cmp 匹配的内容能否直接读成整数常量
            if (c==null) return false; // c 还没确定时，放弃这次改写
            String rem=cmp.group(left?2:3); // 从匹配结果中取出 cmp 匹配的内容
            boolean nonnegative=cmp.group(1).equals(left?"sge":"sle"); // 记下比较方式和 left?"sge":"sle"是否相同
            boolean negative=cmp.group(1).equals(left?"slt":"sgt"); // 记下比较方式和 left?"slt":"sgt"是否相同
            if (c==0 && (activeTrue?nonnegative:negative)) { // 与零比较时，结合哪一侧执行来判断符号条件
                for (String a:active.lines) { // 逐行检查 active 的指令
                    int cut=a.indexOf(" = getelementptr "); // 查找“= getelementptr”首次出现的位置
                    if (cut<1) continue; // 如果 cut 小于 1，就跳过这一项
                    Matcher array=ARRAY_GEP.matcher(a.substring(cut+3)); // 尝试匹配数组元素寻址
                    if (!array.matches() || !rem.equals(array.group(3))) continue; // 如果没有匹配到数组元素寻址或 rem 与元素下标不同，就跳过这一项
                    Integer size=constant(array.group(1).substring(1,array.group(1).indexOf(' '))); // 检查这个操作数能否直接读成整数常量
                    for (String line:parent.lines) if (line.startsWith(rem+" = sub i32 ")) { // 逐行检查上级块的指令
                        Integer shift=constant(line.substring(line.lastIndexOf(", ")+2)); // 检查这个操作数能否直接读成整数常量
                        if (shift==null || size==null || shift<=0) continue; // 如果 shift 还没确定或 size 还没确定或 shift 不超过 0，就跳过这一项
                        boolean divide=active.lines.stream().anyMatch(t->t.contains(" = srem ") || t.contains(" = sdiv ")); // 检查是否至少有一项符合条件
                        return shift*(divide?3L:2L)<=size; // 用取余间隔和范围估计更新是否足够频繁，除法路径更保守
                    } // 上面的情况会直接返回，其余情况继续往下判断
                } // 对 a 的处理结束，继续看下一项
            } // 这个分支到这里结束
            for (String line:parent.lines) if (line.startsWith(rem+" = srem i32 ")) { // 逐行检查上级块的指令
                Integer m=constant(line.substring(line.lastIndexOf(", ")+2)); // 检查这个操作数能否直接读成整数常量
                if (m==null || m<=0) return false; // 如果 m 还没确定或 m 不超过 0，就放弃这次改写
                boolean less=cmp.group(1).startsWith("sl")==left; // 结合比较符号与操作数顺序，弄清哪一侧代表小于
                int ties=cmp.group(1).endsWith("e")?1:0; // cmp.group(1) 以“e”结尾时取 1，否则取 0
                long accepted=less?(long)c+ties:(long)m-1-c+ties; // 根据条件在 (long)c+ties 和 (long)m-1-c+ties 中选一个
                if (!activeTrue) accepted=m-accepted; // 若标记 activeTrue 为假，就用 m 减去 accepted
                boolean costly=active.lines.stream().anyMatch(t->t.contains(" = srem ") || t.contains(" = sdiv ")); // 检查是否至少有一项符合条件
                return costly?4*accepted>=3L*m:8*accepted>=3L*m; // 根据条件在 4*accepted>=3L*m 和 8*accepted>=3L*m 中选一个
            } // 上面的情况会直接返回，其余情况继续往下判断
        } // 这个分支到这里结束
        return false; // 未满足 frequentUpdate 的要求，交回调用者处理
    } // frequentUpdate 处理完毕

    private boolean conditionalUpdate(BasicBlock entry,BasicBlock parent,BasicBlock active, // 对合适的条件更新选择真实或临时目标
                                      BasicBlock idle,String cond,boolean yes) { // idle 是不更新的那一路，yes 标明更新是否在真分支
        if (active.lines.size()<4 || active.lines.size()>7 || idle.lines.size()>3 || !speculatable(idle)) // 检查块中指令数量和结构，有一项不合要求就放弃这次改写
            return false; // 未满足 conditionalUpdate 的要求，交回调用者处理
        if (!frequentUpdate(parent,cond,yes,active)) return false; // 如果 frequentUpdate 的检查未通过，就放弃这次改写

        Matcher store=WRITE32.matcher(active.lines.get(active.lines.size()-2)); // 尝试匹配整数写入
        if (!store.matches()) return false; // 如果没有匹配到整数写入，就放弃这次改写
        String ptr=store.group(2); // 从匹配结果中取出目标地址
        if (ptr.equals("undef") || store.group(1).equals("undef")) return false; // 如果 ptr 与 “undef” 相同或写入值与 “undef” 相同，就放弃这次改写
        List<String> code=new ArrayList<>(); // 准备存放将要生成的指令
        String address=null, cell=null; // 分开记录计算地址的指令和最终要写的单元
        for (String line:active.lines.subList(0,active.lines.size()-2)) { // 逐行检查这一段指令
            Matcher read=READ32.matcher(line); // 尝试匹配整数读取
            if (read.matches()) { // 匹配到整数读取，接着检查它的操作数
                if (address!=null || !read.group(2).equals(ptr)) return false; // 如果 address 已经有值或读取地址与 ptr 不同，就放弃这次改写
                cell=ir.fresh(); // 分配一个新的 %p6opt 名字，避免和原有结果冲突
                address=ir.emit(code,"select i1 "+cond+", ptr "+(yes?ptr:cell)+", ptr "+(yes?cell:ptr)); // 用 select 根据条件取值，结果记作 address
                code.add(read.group(1)+" = load i32, ptr "+address); // 从 address 指向的位置读出保存的值
            } else { // 不是目标访存时，继续检查这条计算是否能提前
                int eq=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
                if (eq<0 || !safeArithmetic(line.substring(eq+3)) || line.contains("undef") || line.contains("poison")) // 检查是否包含需要检查的内容，有一项不合要求就放弃这次改写
                    return false; // 未满足 conditionalUpdate 的要求，交回调用者处理
                code.add(line); // 把这条指令原样加入新列表
            } // 这一类指令的匹配处理完成
        } // 对 line 的处理结束，继续看下一项
        if (cell==null) return false; // cell 还没确定时，放弃这次改写
        if (active.lines.stream().anyMatch(t->t.contains(" = srem ")) // 检查是否包含需要检查的内容
                && parent.lines.stream().anyMatch(t->t.startsWith(cond+" = icmp ") // 确认父块中确实有产生这个条件的比较
                        && (t.endsWith(", 0") || t.contains(" i32 0, ")))) padOnly.add(cell); // 把 cell 加入 padOnly

        initializedCells.add(cell); // 把 cell 加入 initializedCells
        entry.lines.add(0,cell+" = alloca i32"); // 为临时数据分配局部空间
        entry.lines.add(1,"store i32 0, ptr "+cell); // 把这次更新的结果写回目标地址
        code.add("store i32 "+store.group(1)+", ptr "+address); // 把这次更新的结果写回目标地址
        parent.lines.addAll(parent.lines.size()-1,code); // 把这段指令接到 parent 块
        active.lines.subList(0,active.lines.size()-1).clear(); // 清掉将要合并的指令，留下原跳转以便重新接线
        return true; // 告诉调用者这次尝试成功了
    } // conditionalUpdate 处理完毕

    private void mergeGuardedWrite(BasicBlock entry,BasicBlock parent,BasicBlock yes,BasicBlock no,String condition) { // 合并受条件保护且能安全执行的写入
        if (yes.predecessors.size()!=1 || no.predecessors.size()!=1 || yes.lines.size()+no.lines.size()>12 // 检查块的前驱和跳转关系
                || !terminator(yes).startsWith("br label %") || !terminator(yes).equals(terminator(no))) return; // 提前结束当前方法
        if (entry!=null) {sinkStores(yes);sinkStores(no);} // entry 已经有值时，在不改变依赖时把写入移向块尾，在不改变依赖时把写入移向块尾
        int t=storeSuffix(yes), f=storeSuffix(no), count=Math.max(t,f); // 统计真、假分支末尾各有多少次写入，按较多的一边配对
        if (count==0 || count>3 || (t!=f && Math.min(t,f)>0)) return; // 出现“count 为零”等情况之一就提前返回
        if (entry!=null && t!=f && count==1 // 检查所需信息是否齐全
                && conditionalUpdate(entry,parent,t==1?yes:no,t==1?no:yes,condition,t==1)) return; // 提前结束当前方法
        String target=null; // 暂时还没有找到目标
        if (entry!=null && t==1 && f==1) { // 这里处理 entry 已经有值且 t 等于 1 且 f 等于 1 的情况
            Matcher left=WRITE32.matcher(yes.lines.get(yes.lines.size()-2)); // 尝试匹配整数写入
            Matcher right=WRITE32.matcher(no.lines.get(no.lines.size()-2)); // 尝试匹配整数写入
            if (!left.matches() || !right.matches() || !left.group(2).equals(right.group(2))) return; // 如果没有匹配到整数写入或没有匹配到整数写入或目标地址与目标地址不同，就提前返回
            target=left.group(2); // 从匹配结果中取出目标地址
            if (coalesceReads(parent,yes,no,condition,target)) return; // 如果 coalesceReads 的检查通过，就提前返回
        } // 这个分支到这里结束
        int predicated=0; // 把 predicated 设为 0
        List<String> merged=new ArrayList<>(); // 准备存放合并后的指令
        for (BasicBlock arm:List.of(yes,no)) { // 逐个处理这几个候选项
            int n=arm.lines.size()-1-(arm==yes?t:f); // 去除分支末尾的跳转和连续写入，剩下的是准备计算
            if ((arm==yes?t:f)==0 && n>0 && (entry==null || n>3)) return; // 如果 arm==yes?t:f 为零且 n 大于 0 且 entry 还没确定或 n 大于 3，就提前返回
            for (int i=0;i<n;i++) { // 循环变量 i 从 0 开始，i 小于 n 时继续
                String line=arm.lines.get(i); // 取出分支块的指令中下标为 i 的那一行
                int eq=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
                if (eq<0) return; // 如果这行没有定义新值，就提前返回
                String rhs=line.substring(eq+3); // 跳过等号和空格，只保留右侧的计算内容
                Matcher read=READ32.matcher(line); // 尝试匹配整数读取
                if (target!=null && read.matches() && ++predicated==1) { // 这里处理 target 已经有值且匹配到整数读取且++predicated 等于 1 的情况
                    String ptr=read.group(2); // 从匹配结果中取出读取地址
                    String selected=ir.emit(merged,"select i1 "+condition+", ptr " // 用 select 根据条件取值，结果记作 selected
                            +(arm==yes?ptr:target)+", ptr "+(arm==no?ptr:target)); // 有效分支写实际位置，另一个分支使用备用目标
                    merged.add(read.group(1)+" = load i32, ptr "+selected); // 从 selected 指向的位置读出保存的值
                    continue; // 跳过本轮剩下的代码，继续下一轮
                } // 这个分支到这里结束
                if (!safeArithmetic(rhs)) return; // 如果算术操作不能直接提前执行，就提前返回
                merged.add(line); // 把当前项加入合并后的指令
            } // 本轮处理完，更新 i 再检查循环条件
        } // 对 arm 的处理结束，继续看下一项
        Map<String,String> previousReads=t!=f && parent.predecessors.size()==1 // 两边写入次数不同才可能需要寻找之前读到的旧值
                ?knownMemory(parent.predecessors.get(0),Map.of(),null):Map.of(); // 父块只有一个前驱时查它的已知内存，否则先用空表
        Map<String,String> old=t==f?Map.of():knownMemory(parent,previousReads,null); // 按“t 等于 f”的判断结果选择原值的取值
        for (int i=0;i<count;i++) { // 循环变量 i 从 0 开始，i 小于 count 时继续
            Matcher a=WRITE32.matcher(yes.lines.get(yes.lines.size()-1-t+(t==0?0:i))); // 尝试匹配整数写入
            Matcher b=WRITE32.matcher(no.lines.get(no.lines.size()-1-f+(f==0?0:i))); // 尝试匹配整数写入
            boolean left=a.matches(), right=b.matches(); // 分别记下真分支和假分支在这里有没有写入
            String ptr=left?a.group(2):b.group(2); // 左侧符合条件时取目标地址，否则取目标地址
            if (left && right && !ptr.equals(b.group(2))) return; // 两边都写内存却写到不同位置时，不能只选择一个值写回
            String previous=old.get(ptr); // 从 old 中查 ptr 对应的值
            if (t!=f && (previous==null || previous.equals("undef"))) { // 检查所需信息是否齐全
                if (entry==null || count!=1 || !ptr.startsWith("%")) return; // 如果 entry 还没确定或 count 不等于 1 或 ptr 不是局部名字，就提前返回
                if (scratch==null) { // 这里处理 scratch 还没确定的情况
                    scratch=ir.fresh(); // 分配一个新的 %p6opt 名字，避免和原有结果冲突
                    discardSlots.add(scratch); // 把 scratch 加入 discardSlots
                    entry.lines.add(0,scratch+" = alloca i32"); // 为临时数据分配局部空间
                } // 这个分支到这里结束
                String address=ir.emit(merged,"select i1 "+condition+", ptr "+(left?ptr:scratch) // 用 select 根据条件取值，结果记作 address
                        +", ptr "+(right?ptr:scratch)); // 这一侧原本不写入时，改用不会破坏真实结果的临时地址
                merged.add("store i32 "+(left?a.group(1):b.group(1))+", ptr "+address); // 把这次更新的结果写回目标地址
                continue; // 跳过本轮剩下的代码，继续下一轮
            } // 这个分支到这里结束
            String select=ir.emit(merged,"select i1 "+condition+", i32 "+(left?a.group(1):previous) // 用 select 根据条件取值，结果记作 select
                    +", i32 "+(right?b.group(1):previous)); // 有对应写入就选新值，否则选原来保留的值
            merged.add("store i32 "+select+", ptr "+ptr); // 把这次更新的结果写回目标地址
        } // 本轮处理完，更新 i 再检查循环条件
        parent.lines.addAll(parent.lines.size()-1,merged); // 把这段指令接到 parent 块
        yes.lines.subList(0,yes.lines.size()-1).clear(); // 清空 yes.lines.subList(0,yes.lines.size()-1)，避免沿用上次的记录
        no.lines.subList(0,no.lines.size()-1).clear(); // 清空 no.lines.subList(0,no.lines.size()-1)，避免沿用上次的记录
    } // mergeGuardedWrite 处理完毕

    private boolean flattenLogic(Map<String,BasicBlock> blocks, BasicBlock from, String cond, // 在右侧可提前执行时化简短路逻辑
                                 BasicBlock rhs, BasicBlock done, boolean and) { // rhs 是短路时可能跳过的计算，done 是两路汇合的地方
        if (done.predecessors.size()!=2 || !done.lines.get(0).contains(" = phi i1 ") // 右边的表达式原来可能被短路跳过。例如 read() 就不能提前执行
                || !terminator(rhs).equals("br label %"+done.name) || !speculatable(rhs)) return false; // 未满足 flattenLogic 的要求，交回调用者处理
        List<String> merged=new ArrayList<>(rhs.lines.subList(0,rhs.lines.size()-1)); // 复制块末跳转之前的计算，跳转稍后单独处理
        for (String line:done.lines) { // 逐行检查结束块的指令
            if (!line.contains(" = phi ")) {merged.add(line);continue;} // line 中没有 “= phi”时，把当前项加入合并后的指令，跳到下一轮
            String type=line.contains(" = phi i1 ")?"i1 ":line.contains(" = phi i32 ")?"i32 ":null; // 这里只能把布尔和 i32 的 phi 改成对应类型的 select
            String left=edgeValue(line,and?rhs.name:from.name), right=edgeValue(line,and?from.name:rhs.name); // 逻辑与、逻辑或的短路方向相反，取值时也要对调来源
            if (type==null || left==null || right==null) return false; // 如果 type 还没确定或 left 还没确定或 right 还没确定时，放弃这次改写
            merged.add(line.substring(0,line.indexOf(" = "))+" = select i1 "+cond+", "+type+left+", "+type+right); // 用 select 根据条件选出要保留的值
        } // 对 line 的处理结束，继续看下一项
        absorb(blocks,from,done,merged); // 把后继指令并入当前块并修正 phi 来源
        blocks.remove(rhs.name); // 从块表移除已被替代的等号右侧的表达式的标签
        return true; // 告诉调用者这次尝试成功了
    } // flattenLogic 处理完毕

    void collapseBranches(Map<String,BasicBlock> blocks,boolean finish) { // 反复寻找可以合在一起的块，改成功一次就重新检查跳转关系
        scratch=null; // 先不分配备用写入地址，真正需要时再申请
        ProvenRead witness=new ProvenRead(finish?blocks:null); // 只在完整轮传入块表，让它查数组容量和已知的下标范围
        boolean changed; // 记住这轮有没有合并块，决定要不要从头再扫
        do { // 先执行一遍，后面根据本轮有没有变化决定是否重来
            changed = false; // 开始新一轮，先清掉上次的改动标记
            rebuildPredecessors(blocks); // 每次合并都可能改变前驱，不能拿着旧的前驱数量判断下一次合并
            for (BasicBlock b : blocks.values()) { // 依次查看每个块最后一条跳转，寻找能合并的路径
                String branch = terminator(b); // 取出块末指令，看下一步跳到哪里或返回什么
                if (branch.startsWith("br label %")) { // 第一种情况是无条件跳转，例如 A 执行完一定去 B
                    BasicBlock child = blocks.get(branch.substring(10)); // 去掉 br label % 这个前缀，按剩下的名字找到 B
                    if (child != b && child.predecessors.size() == 1 && !child.lines.get(0).contains(" = phi ")) { // 不能是自跳，B 只能从 A 进来，且 B 开头不能有 phi
                        absorb(blocks, b, child, child.lines); // 删掉 A 到 B 的跳转，把 B 的指令接到 A 后面
                        changed = true; // 这个子块已经并入父块，需要重新分析新结构
                        break; // 刚删过块，结束这次遍历，回到外层重新计算前驱
                    } // 这个分支到这里结束
                    continue; // 这条无条件跳转没法合并，继续检查下一个块
                } // 这个分支到这里结束
                Matcher cond = COND.matcher(branch); // 尝试提取分支条件以及真、假两个去向
                if (!cond.matches()) continue; // 例如 ret 没有真假两个去向，这里不需要处理
                BasicBlock yes = blocks.get(cond.group(2)), no = blocks.get(cond.group(3)); // 按两个目标标签找出真分支和假分支
                if (yes!=no && yes!=b && no!=b) { // 两条分支必须不同，而且不能直接跳回当前块
                    if (flattenLogic(blocks,b,cond.group(1),yes,no,true) // 先尝试合并条件为真时还要继续判断的短路结构
                            || flattenLogic(blocks,b,cond.group(1),no,yes,false)) { // 再交换两个去向，试试条件为假时才继续判断的情况
                        changed=true; // 短路结构合并成功，下一轮按新结构再查
                        break; // 已经改过块表，停止本次遍历并重新建前驱
                    } // 这个分支到这里结束
                    factorBranchPrefix(blocks,b,yes,no); // 两条路径开头若有相同的计算，挪到判断前只做一次
                    if (!finish || !mergeReadUpdate(blocks,b,yes,no,cond.group(1))) // 完整轮先尝试合并读后更新，第一轮会跳过这个尝试
                        mergeGuardedWrite(finish?blocks.get("entry"):null,b,yes,no,cond.group(1)); // 上一步没做或没成功，才尝试合并带条件的写入
                } // 这个分支到这里结束
                if (yes == no || yes == b || no == b // 排除两个目标相同或某一边直接跳回本块的情况
                        || yes.lines.size()+no.lines.size()>22) continue; // 两边合计超过 22 条指令时，同时执行两边可能更慢
                if (Math.min(yes.lines.size(),no.lines.size())==1 // 如果短的一边只剩下最后的跳转或返回
                        && Math.max(yes.lines.size(),no.lines.size())>7) continue; // 长的一边超过 7 条就跳过，免得短路径也要做太多运算
                String left = terminator(yes), right = terminator(no); // 看两侧最后是直接返回，还是都跳到同一汇合块
                List<String> merged=guardedArithmetic(yes,cond.group(1),true,finish,witness); // 先把真分支可提前的计算放在临时列表里，此时还没改原块
                if (merged==null) continue; // 真分支有不能安全提前的操作，就保留原来的判断
                List<String> other=guardedArithmetic(no,cond.group(1),false,finish,witness); // 对假分支做同样的检查，注意它对应条件为假的情况
                if (other==null) continue; // 另一边也要能安全执行，才能用 select 代替跳转
                merged.addAll(other); // 两边都通过检查，先把两组计算接在一起
                String select = "select i1 " + cond.group(1) + ", i32 "; // 复用原来的判断条件，后面用它在两个 i32 值中选一个
                if (left.startsWith("ret i32 ") && right.startsWith("ret i32 ")) { // 第一种形状是两边都直接返回一个整数
                    String result = ir.emit(merged, select+left.substring(8)+", i32 "+right.substring(8)); // 条件为真就取左边的返回值，为假就取右边的返回值
                    merged.add("ret i32 " + result); // 原先两处 ret 变成一次 ret，返回刚才选出的值
                    b.lines.remove(b.lines.size()-1); // 删掉原来跳向两个返回块的条件跳转
                    b.lines.addAll(merged); // 把合并后的计算、select 和 ret 接在当前块末尾
                } else if (left.startsWith("br label %") && left.equals(right)) { // 第二种形状是两边都无条件跳向同一个汇合块
                    BasicBlock join = blocks.get(left.substring(10)); // 根据共同目标的标签找到汇合块
                    if (join == b || join.predecessors.size()!=2) continue; // 汇合块不能是当前块，也不能还有第三条进来的路径
                    boolean valid = true; // 暂时认为可以合并，下面要逐条核对所有 phi
                    for (String line : join.lines) { // 检查汇合块从接收输入到最终跳转的每一条指令
                        if (!line.contains(" = phi ")) { merged.add(line); continue; } // 普通指令直接跟在合并后的结果后面，原有顺序不变
                        if (!line.contains(" = phi i32 ")) { valid=false; break; } // 这里只会把 i32 的 phi 换成 select，其他类型先不动
                        String a = edgeValue(line,yes.name), c = edgeValue(line,no.name); // 取出从真分支来要用的 a，以及从假分支来要用的 c
                        if (a==null || c==null) { valid=false; break; } // 缺少任何一侧的输入，就不能确定 select 应该选谁
                        merged.add(line.substring(0,line.indexOf(" = "))+ " = " +select+a+", i32 "+c); // 保留 phi 的结果名，原来按来源块选值，现在按条件选值
                    } // 汇合块里能否全部改写，到这里就检查清楚了
                    if (!valid) continue; // 有一个 phi 无法改写，就丢弃临时方案，保留这次分支
                    absorb(blocks, b, join, merged); // 把汇合块的计算并入当前块，后继 phi 的来源也一起修正
                } else continue; // 两侧既不都返回也不跳向同一目标，保留原结构
                blocks.remove(yes.name); // 真分支的工作已移入当前块，删掉原来的真分支块
                blocks.remove(no.name); // 假分支的工作也已移入当前块，删掉原来的假分支块
                changed = true; // 告诉外层循环本轮确实改过控制流
                break; // 块表已变，先退出这层遍历
            } // 本轮找到了可合并的块，或者已经查完所有块
        } while (changed); // 只要刚才合并过，就重建前驱再查，直到一轮都没合并
    } // 这一轮能够合并的分支已处理完毕

    private record Increment(String cond, boolean onTrue, boolean subtract, String step) {} // 表示条件、分支方向、加减符号和步长

    private String groupedSteps(String dest,String rhs,Map<String,Set<String>> incoming, // 合并影响同一状态的条件增减链
                                Map<String,String> defs,List<String> out) { // defs 查每个值的定义，out 收集整理后的步长计算
        if (!rhs.startsWith("select i1 ") || incoming.values().stream().noneMatch(s->s.contains(dest))) return rhs; // 检查是否包含需要检查的内容，满足条件时保留原表达式
        List<Increment> chain=new ArrayList<>(); // 准备存放相互依赖的运算
        String current=rhs; // 把 rhs 作为当前值
        while (true) { // 沿当前关系继续找，遇到下面的退出条件才停
            Matcher choice=CHOICE.matcher(current); // 尝试匹配整数 select
            if (!choice.matches()) return rhs; // 如果没有匹配到整数 select，就保留原表达式
            String base=null; // 暂时还没有找到基址
            for (int side=2;side<=3;side++) { // 循环变量 side 从 2 开始，side 不超过 3 时继续
                Matcher op=BINARY.matcher(defs.getOrDefault(choice.group(side),"")); // 按整数二元运算的格式匹配，提取运算符和左右两项
                String source=choice.group(5-side); // 从匹配结果中取出 choice 匹配的内容
                if (!op.matches() || !(op.group(1).equals("add") || op.group(1).equals("sub"))) continue; // 如果没有匹配到整数二元运算或不满足“操作是 add 或操作是 sub”，就跳过这一项
                String step=op.group(3); // 从匹配结果中取出右操作数
                if (!op.group(2).equals(source)) { // 这里处理左操作数与 source 不同的情况
                    if (!op.group(1).equals("add") || !op.group(3).equals(source)) continue; // 如果操作不是 add 或右操作数与 source 不同，就跳过这一项
                    step=op.group(2); // 从匹配结果中取出左操作数
                } // 这个分支到这里结束
                base=source; // 把 source 作为基址
                chain.add(new Increment(choice.group(1),side==2,op.group(1).equals("sub"),step)); // 记下这个条件在哪一侧生效、做加法还是减法、每次改多少
                break; // 退出这层循环，不再检查后面的项
            } // 本轮处理完，更新 side 再检查循环条件
            if (base==null) return rhs; // base 还没确定时，保留原表达式
            if (incoming.getOrDefault(base,Set.of()).contains(dest)) { // 检查这串更新的结果会不会沿回边再次成为起点
                if (chain.size()<2) return rhs; // 如果相互依赖的运算的数量小于 2，就保留原表达式
                String delta="0"; // 把变化量设为 0
                for (Increment incr:chain) { // 从相互依赖的运算中逐个取出 incr
                    String value=ir.emit(out,"select i1 "+incr.cond+", i32 " // 用 select 根据条件取值，结果记作 value
                            +(incr.onTrue?incr.step:"0")+", i32 "+(incr.onTrue?"0":incr.step)); // 需要更新才加原步长，不需要更新时步长取 0
                    delta=ir.emit(out,(incr.subtract?"sub":"add")+" i32 "+delta+", "+value); // 用 delta 减去 value
                } // 对 incr 的处理结束，继续看下一项
                return "add i32 "+base+", "+delta; // 用原值加刚选好的步长，一次完成条件更新
            } // 上面的情况会直接返回，其余情况继续往下判断
            current=defs.getOrDefault(base,""); // 优先查每个名字对应的定义，查不到就用空串
        } // 重新检查循环条件，决定是否继续
    } // groupedSteps 处理完毕

    void conditionalSteps(Collection<BasicBlock> blocks) { // 改写条件步进，减少跨迭代的串行依赖
        Map<String,Set<String>> incoming=new LinkedHashMap<>(); // 建表记录各条来边带来的值
        for (BasicBlock b:blocks) for (String line:b.lines) { // 逐块逐行检查函数里的指令
            if (!line.contains(" = phi i32 ")) break; // 如果 line 中没有 “= phi i32”，就停止这次查找
            String name=line.substring(0,line.indexOf(" = ")); // 取等号左侧定义的结果名
            Matcher edge=INCOMING.matcher(line); // 尝试匹配 phi 的值和来源块
            while (edge.find()) incoming.computeIfAbsent(name,k->new HashSet<>()).add(edge.group(1)); // 在这条指令里继续查找 phi 的值和来源块
        } // 对 line 的处理结束，继续看下一项
        for (BasicBlock b:blocks) { // 逐块寻找由条件选择控制的增量
            Map<String,String> defs=new LinkedHashMap<>(); // 建表记录每个名字对应的定义
            List<String> out=new ArrayList<>(); // 准备存放新生成的指令
            for (String line:b.lines) { // 逐行检查 b 的指令
                int eq=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
                if (eq>=0) { // 这里处理这行定义了新值的情况
                    String dest=line.substring(0,eq), rhs=line.substring(eq+3); // 分出要更新的变量名和实际运算
                    rhs=groupedSteps(dest,rhs,incoming,defs,out); // 合并影响同一状态的条件增减链
                    line=dest+" = "+rhs; // 把结果名和右侧计算拼成一条新的 IR 指令
                    Matcher choice=CHOICE.matcher(rhs); // 尝试匹配整数 select
                    if (choice.matches()) { // 匹配到整数 select 时进入这个分支
                        Matcher a=BINARY.matcher(defs.getOrDefault(choice.group(2),"")); // 按整数二元运算的格式匹配，提取运算符和左右两项
                        Matcher c=BINARY.matcher(defs.getOrDefault(choice.group(3),"")); // 按整数二元运算的格式匹配，提取运算符和左右两项
                        if (a.matches() && c.matches() && a.group(1).equals(c.group(1))) { // 这里处理匹配到整数二元运算且匹配到整数二元运算且运算符与运算符相同的情况
                            boolean update=(a.group(1).equals("add") || a.group(1).equals("sub")) // 先看是否通过加法或减法更新
                                    && incoming.getOrDefault(a.group(2),Set.of()).contains(dest); // 确认这次产生的值会沿回边再次参与更新
                            if (update && a.group(2).equals(c.group(2))) { // 这里处理标记 update 为真且左操作数与左操作数相同的情况
                                String delta=ir.emit(out,"select i1 "+choice.group(1) // 用 select 根据条件取值，结果记作 delta
                                        +", i32 "+a.group(3)+", i32 "+c.group(3)); // 按条件选择一个增量，后面只用做一次加法
                                rhs=a.group(1)+" i32 "+a.group(2)+", "+delta; // 把各部分拼成等号右侧的表达式
                            } // 这个分支到这里结束
                            line=dest+" = "+rhs; // 把结果名和右侧计算拼成一条新的 IR 指令
                            choice=CHOICE.matcher(rhs); // 尝试匹配整数 select
                        } // 这个分支到这里结束
                    } // 这一类指令的匹配处理完成
                    if (choice.matches()) { // 匹配到整数 select 时进入这个分支
                        for (int side=2;side<=3;side++) { // 循环变量 side 从 2 开始，side 不超过 3 时继续
                            String update=choice.group(side), base=choice.group(5-side); // 从匹配结果中分别取出 choice 匹配的内容、choice 匹配的内容
                            if (!incoming.getOrDefault(base,Set.of()).contains(dest)) continue; // 结果没有沿回边传给起始变量，就不属于这里要合并的更新
                            Matcher op=BINARY.matcher(defs.getOrDefault(update,"")); // 按整数二元运算的格式匹配，提取运算符和左右两项
                            if (!op.matches() || !(op.group(1).equals("add") || op.group(1).equals("sub"))) continue; // 如果没有匹配到整数二元运算或不满足“操作是 add 或操作是 sub”，就跳过这一项
                            String step=op.group(3); // 从匹配结果中取出右操作数
                            if (!op.group(2).equals(base)) { // 这里处理左操作数与 base 不同的情况
                                if (!op.group(1).equals("add") || !step.equals(base)) continue; // 如果操作不是 add 或 step 与 base 不同，就跳过这一项
                                step=op.group(2); // 从匹配结果中取出左操作数
                            } // 这个分支到这里结束
                            String delta=ir.emit(out,"select i1 "+choice.group(1)+", i32 " // 用 select 根据条件取值，结果记作 delta
                                    +(side==2?step:"0")+", i32 "+(side==3?step:"0")); // 需要增加的一侧选步长，另一侧用 0
                            rhs=op.group(1)+" i32 "+base+", "+delta; // 把各部分拼成等号右侧的表达式
                            line=dest+" = "+rhs; // 把结果名和右侧计算拼成一条新的 IR 指令
                            break; // 退出这层循环，不再检查后面的项
                        } // 本轮处理完，更新 side 再检查循环条件
                    } // 这一类指令的匹配处理完成
                    defs.put(dest,rhs); // 按结果名记住生成它的指令，方便稍后反查
                } // 这个分支到这里结束
                out.add(line); // 把这条指令原样加入新列表
            } // 对 line 的处理结束，继续看下一项
            b.lines=out; // 把整理后的指令写回 b 块
        } // 对 b 的处理结束，继续看下一项
    } // conditionalSteps 处理完毕

    void padUpdates(Map<String,BasicBlock> blocks) { // 为适合的局部数组扩展并初始化额外单元
        BasicBlock entry=blocks.get("entry"); // 找到入口块，查看函数开始时的指令
        Map<String,Integer> total=new LinkedHashMap<>(), old=new LinkedHashMap<>(); // 分别记录合计结果、原值

        Set<String> moved=new HashSet<>(); // 用集合记录已移走的指令
        for (BasicBlock b:blocks.values()) { // 逐块检查能不能给可能被忽略的写入留一个备用位置
            Map<String,String> local=new LinkedHashMap<>(); // 用 local 保存对应关系，保留插入顺序
            List<String> output=new ArrayList<>(); // 准备存放输出内容
            for (String s:b.lines) { // 逐行检查 b 的指令
                int at=s.indexOf(" = getelementptr "); // 查找“= getelementptr”首次出现的位置
                if (at>0) local.put(s.substring(0,at),s.substring(at+3)); // 若 at 大于 0，就把这次算出的值记到 local，后面用同一名字就能取到
                Matcher choose=POINTER_CHOICE.matcher(s); // 尝试匹配在两个指针间选择的 select
                if (choose.matches()) { // 匹配到在两个指针间选择的 select 时进入这个分支
                    boolean yes=initializedCells.contains(choose.group(4)); // 记下 initializedCells 里是否有假时的地址
                    String cell=choose.group(yes?4:3); // 从匹配结果中取出 choose 匹配的内容
                    Matcher gep=ARRAY_GEP.matcher(local.getOrDefault(choose.group(yes?3:4),"")); // 尝试匹配数组元素寻址
                    if (initializedCells.contains(cell) && !moved.contains(cell) && gep.matches() // 检查数组元素寻址的格式和操作数
                            && entry.lines.contains(gep.group(2)+" = alloca "+gep.group(1))) { // 确认数组确实在当前函数的入口分配
                        String base=gep.group(2); // 从匹配结果中取出数组基址
                        Integer n=constant(gep.group(1).substring(1,gep.group(1).indexOf(' '))); // 检查这个操作数能否直接读成整数常量
                        if (n!=null && n>0 && n<Integer.MAX_VALUE-512 && total.getOrDefault(base,n)-n<256) { // 检查结果是否会超出整数范围
                            int slot=total.getOrDefault(base,n); // 优先查合计结果，查不到就用 n

                            if (!padOnly.contains(cell)) { output.add(s); continue; } // padOnly 中没有 cell 时，把这条指令原样加入新列表，跳到下一轮
                            total.put(base,slot+1); // 记下合计结果，按 base 查找
                            String index=ir.emit(output,"select i1 "+choose.group(2)+", i32 " // 用 select 根据条件取值，结果记作 index
                                    +(yes?gep.group(3):slot)+", i32 "+(yes?slot:gep.group(3))); // 需要写入时选原下标，否则改选预留位置

                            old.put(base,n); // 在 old 中记录 base 对应 n
                            moved.add(cell); // 把 cell 记入已移走的指令的集合
                            s=choose.group(1)+" = getelementptr "+gep.group(1)+", ptr "+base+", i32 0, i32 "+index; // 拼好寻址指令，后面再补上具体下标
                        } // 这个分支到这里结束
                    } // 这个分支到这里结束
                } // 这一类指令的匹配处理完成
                output.add(s); // 把这条指令原样加入新列表
            } // 对 s 的处理结束，继续看下一项
            b.lines=output; // 把整理后的指令写回 b 块
        } // 对 b 的处理结束，继续看下一项
        if (total.isEmpty()) return; // 如果合计结果为空，就提前返回
        for (var change:total.entrySet()) { // 逐项取出 total 里的键和对应的值
            String base=change.getKey(); // 取出当前表项的键，定位对应的基址
            int n=old.get(base), m=change.getValue(); // 取出原容量和补齐后的新容量
            String type="["+m+" x i32]"; // 把各部分拼成类型
            int at=entry.lines.indexOf(base+" = alloca ["+n+" x i32]"); // 查找目标内容首次出现的位置
            entry.lines.set(at,base+" = alloca "+type); // 为临时数据分配局部空间
            for (int i=n;i<m;i++) { // 循环变量 i 从 n 开始，i 小于 m 时继续
                String cell=ir.fresh(); // 分配一个新的 %p6opt 名字，避免和原有结果冲突
                entry.lines.add(++at,cell+" = getelementptr "+type+", ptr "+base+", i32 0, i32 "+i); // 按元素类型和下标算地址，暂时不读写内存
                entry.lines.add(++at,"store i32 0, ptr "+cell); // 把这次更新的结果写回目标地址
            } // 本轮处理完，更新 i 再检查循环条件
        } // 对 change 的处理结束，继续看下一项
        for (BasicBlock b:blocks.values()) { // 遍历所有引用，分配和取地址用的数组长度需要一起改
            b.lines.replaceAll(line->{ // 按新的替换关系逐项改写 b.lines
                int at=line.indexOf(" = getelementptr "); // 查找“= getelementptr”首次出现的位置
                if (at<1) return line; // 如果 at 小于 1，就保留原指令
                Matcher gep=ARRAY_GEP.matcher(line.substring(at+3)); // 尝试匹配数组元素寻址
                if (!gep.matches() || !total.containsKey(gep.group(2))) return line; // 如果没有匹配到数组元素寻址或 total 中没有数组基址，就保留原指令
                String base=gep.group(2); // 从匹配结果中取出数组基址
                return line.replace("getelementptr ["+old.get(base)+" x i32]", "getelementptr ["+total.get(base)+" x i32]"); // 把寻址指令中的数组长度同步换成新长度
            }); // 这个条目的处理结束
        } // 对 b 的处理结束，继续看下一项
    } // padUpdates 处理完毕

    void colocateScratch(Map<String,BasicBlock> blocks) { // 将临时写入位置与合适的数组存储合并
        BasicBlock entry=blocks.get("entry"); // 找到入口块，查看函数开始时的指令
        Map<String,Integer> padding=new LinkedHashMap<>(); // 建表记录需要补齐的位置
        for (BasicBlock block:blocks.values()) { // 逐块查找能与原数组共用存储的临时写入槽
            Map<String,String> pointers=new LinkedHashMap<>(); // 建表记录可复用的指针
            List<String> lines=new ArrayList<>(); // 准备存放指令文本
            for (String line:block.lines) { // 逐行检查当前块的指令
                int at=line.indexOf(" = getelementptr "); // 查找“= getelementptr”首次出现的位置
                if (at>=0) pointers.put(line.substring(0,at),line.substring(at+3)); // 若这行定义了新值，就记下可复用的指针
                Matcher pick=POINTER_CHOICE.matcher(line); // 尝试匹配在两个指针间选择的 select
                if (pick.matches()) { // 匹配到在两个指针间选择的 select 时进入这个分支
                    boolean left=discardSlots.contains(pick.group(4)); // 记下 discardSlots 里是否有假时的地址
                    Matcher gep=ARRAY_GEP.matcher(pointers.getOrDefault(pick.group(left?3:4),"")); // 尝试匹配数组元素寻址
                    if (discardSlots.contains(pick.group(left?4:3)) && gep.matches() // 检查数组元素寻址的格式和操作数
                            && entry.lines.contains(gep.group(2)+" = alloca "+gep.group(1))) { // 只改写能找到原始局部分配的数组
                        Integer n=constant(gep.group(1).substring(1,gep.group(1).indexOf(' '))); // 检查这个操作数能否直接读成整数常量
                        if (n!=null && n>0 && n<Integer.MAX_VALUE && gep.group(1).equals("["+n+" x i32]")) { // 检查结果是否会超出整数范围
                            padding.put(gep.group(2),n); // 记下需要补齐的位置，按数组基址查找
                            String index=ir.emit(lines,"select i1 "+pick.group(2)+", i32 " // 用 select 根据条件取值，结果记作 index
                                    +(left?gep.group(3):n)+", i32 "+(left?n:gep.group(3))); // 在原下标和数组末尾预留的位置之间做选择
                            line=pick.group(1)+" = getelementptr ["+(n+1)+" x i32], ptr "+gep.group(2) // 拼好寻址指令，后面再补上具体下标
                                    +", i32 0, i32 "+index; // 用刚选出的下标生成实际写入地址
                        } // 这个分支到这里结束
                    } // 这个分支到这里结束
                } // 这一类指令的匹配处理完成
                lines.add(line); // 把这条指令原样加入新列表
            } // 对 line 的处理结束，继续看下一项
            block.lines=lines; // 把整理后的指令写回 block 块
        } // 对 block 的处理结束，继续看下一项
        for (var item:padding.entrySet()) { // 逐项取出 padding 里的键和对应的值
            String base=item.getKey()+" = alloca ["; // 把结果名和右侧计算拼成一条新的 IR 指令
            int n=item.getValue(); // 取出当前表项中保存的值
            int i=entry.lines.indexOf(base+n+" x i32]"); // 查找目标内容首次出现的位置
            entry.lines.set(i,base+(n+1)+" x i32]"); // 把改写后的内容放回入口块的指令的对应位置
        } // 对 item 的处理结束，继续看下一项
    } // colocateScratch 处理完毕

} // BranchOptimizer 的定义到这里结束

final class ProvenRead { // 利用数组容量和已知下标约束检查读取
    private static final Pattern ARRAY=Pattern.compile("(%\\w+) = alloca \\[(\\d+) x i32\\]"); // 定义正则，后面用来识别数组定义或地址
    private static final Pattern AT=Pattern.compile("(%\\w+) = getelementptr \\[(\\d+) x i32\\], ptr (%\\w+), i32 0, i32 (%\\w+)"); // 定义正则，后面用来识别数组地址
    private record Address(String index,int size) {} // 保存下标与所在数组的容量
    private final Map<String,Integer> arrays=new HashMap<>(); // 建表记录数组信息
    private static final Pattern USE=Pattern.compile("%[\\w.$]+"); // 定义正则，后面用来识别变量引用
    private final Map<String,BasicBlock> blocks; // 保存块表，沿前驱确认读取地址是否安全时要用

    ProvenRead(Map<String,BasicBlock> blocks) { // 收集入口中静态可知的局部数组长度
        this.blocks=blocks; // 把传入的标签对应的基本块保存在当前对象中
        if (blocks==null) return; // blocks 还没确定时，提前返回
        BasicBlock entry=blocks.get("entry"); // 找到入口块，查看函数开始时的指令
        if (entry!=null) for (String line:entry.lines) { // 这里处理 entry 已经有值的情况
            Matcher m=ARRAY.matcher(line); // 尝试匹配数组定义或地址
            if (!m.matches()) continue; // 如果没有匹配到数组定义或地址，就跳过这一项
            Integer size=constant(m.group(2)); // 检查 m 匹配出的第 2 项能否直接读成整数常量
            if (size!=null && size>0) arrays.put(m.group(1),size); // 若 size 已经有值且 size 大于 0，就记下数组信息，按 m 匹配出的第 1 项查找
        } // 对 line 的处理结束，继续看下一项
    } // 构造完成，后面可以使用这个对象

    private void collect(Map<String,Address> locations,String line) { // 建立指针与数组下标、大小之间的映射
        Matcher m=AT.matcher(line); // 尝试匹配数组地址
        if (!m.matches()) return; // 如果没有匹配到数组地址，就提前返回
        Integer size=arrays.get(m.group(3)); // 查找数组信息
        if (size!=null && size.equals(constant(m.group(2)))) // size 已经有值且 size 与解析出的整数相同时，记下访问的内存位置，按 m 匹配出的第 1 项查找
            locations.put(m.group(1),new Address(m.group(4),size)); // 记下访问的内存位置，按 m 匹配出的第 1 项查找
    } // collect 处理完毕

    boolean slowFeedback(BasicBlock arm) { // 识别会加长循环反馈依赖的路径
        if (arm.predecessors.size()!=1 || !terminator(arm).startsWith("br label %")) return false; // 如果分支块的前驱并非恰好 1 个或这条指令不是无条件跳转，就返回假
        BasicBlock parent=arm.predecessors.get(0); // 取出第一个前驱，检查从哪里进入当前块
        if (parent.predecessors.size()!=1) return false; // 如果上级块的前驱并非恰好 1 个，就返回假
        BasicBlock head=parent.predecessors.get(0); // 取出第一个前驱，检查从哪里进入当前块
        BasicBlock join=blocks.get(terminator(arm).substring(10)); // 按跳转目标找汇合块
        if (!terminator(join).equals("br label %"+head.name)) return false; // 检查块末跳转是否符合预期，满足条件时返回假
        Matcher branch=COND.matcher(terminator(parent)); // 尝试提取分支条件以及真、假两个去向
        if (!branch.matches()) return false; // 如果没有匹配到条件跳转，就返回假
        BasicBlock other=blocks.get(branch.group(branch.group(2).equals(arm.name)?3:2)); // 找到条件成立时会进入的块
        for (String line:other.lines) if (READ32.matcher(line).matches()) return false; // 逐行检查 other 的指令
        String prefix=branch.group(1)+" = "; // 把结果名和右侧计算拼成一条新的 IR 指令
        for (String line:parent.lines) { // 逐行检查上级块的指令
            if (!line.startsWith(prefix)) continue; // 如果 line 不以 prefix 开头，就跳过这一项
            Matcher cmp=COMPARE.matcher(line.substring(prefix.length())); // 尝试提取比较方式和左右两个操作数
            if (!cmp.matches()) return false; // 如果没有匹配到整数比较，就返回假
            Set<String> next=new HashSet<>(); // 用集合记录下一轮使用的值
            for (String phi:head.lines) { // 逐行检查循环头的指令
                int at=phi.indexOf(" = phi i32 "); // 查找“= phi i32”首次出现的位置
                if (at<0) break; // 如果这行没有定义新值，就停止这次查找
                String x=phi.substring(0,at); // 取等号左侧定义的结果名
                if (cmp.group(2).equals(x) || cmp.group(3).equals(x)) { // 这里处理左操作数与 x 相同或右操作数与 x 相同的情况
                    String target=edgeValue(phi,join.name); // 从 phi 中找出来自汇合块的标签的值
                    if (target!=null) next.add(target); // 若 target 已经有值，就把 target 加入 next
                } // 这个分支到这里结束
            } // 对 phi 的处理结束，继续看下一项
            return !next.isEmpty() && feedsDivisions(arm,next); // 还有后续使用者时，继续检查结果最终会不会成为除法的输入
        } // 对 line 的处理结束，继续看下一项
        return false; // 返回假，表示这个条件不成立
    } // slowFeedback 处理完毕

    boolean feedsDivisions(BasicBlock arm) { // 从当前分支开始检查后续除法依赖
        return feedsDivisions(arm,null); // 结合目标集合追踪汇合后的除法依赖
    } // feedsDivisions 处理完毕

    private boolean feedsDivisions(BasicBlock arm,Set<String> targets) { // 结合目标集合追踪汇合后的除法依赖
        String end=terminator(arm); // 取出块末指令，看下一步跳到哪里或返回什么
        if (!end.startsWith("br label %")) return false; // 如果这条指令不是无条件跳转，就返回假
        BasicBlock join=blocks.get(end.substring(10)); // 按跳转目标找汇合块
        Map<String,Integer> depth=new HashMap<>(); // 建表记录嵌套深度
        for (String line:join.lines) { // 逐行检查汇合块的指令
            int eq=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            if (eq<0) continue; // 没有等号就没有新的定义，继续看下一条
            String rhs=line.substring(eq+3); // 跳过等号和空格，只保留右侧的计算内容
            int d=rhs.startsWith("phi i32 ")?0:-1; // rhs 以“phi i32”开头时取 0，否则取 -1
            Matcher m=USE.matcher(rhs); // 尝试匹配变量引用
            while (m.find()) d=Math.max(d,depth.getOrDefault(m.group(),-1)); // 在这条指令里继续查找变量引用
            if (d<0) continue; // 如果 d 小于 0，就跳过这一项
            if (rhs.startsWith("srem ") || rhs.startsWith("sdiv ")) d++; // 若 rhs 以“srem”开头或 rhs 以“sdiv”开头，就把 d 加一
            if (d>=2 && (targets==null || targets.contains(line.substring(0,eq)))) return true; // 检查是否包含需要检查的内容，匹配成功就返回真
            depth.put(line.substring(0,eq),d); // 记下嵌套深度
        } // 对 line 的处理结束，继续看下一项
        return false; // 返回假，表示这个条件不成立
    } // feedsDivisions 处理完毕

    String substitute(BasicBlock arm,String ptr) { // 寻找同一数组上已经读过的替代地址
        if (arm.lines.size()>5) return null; // 如果分支块有超过 5 条指令，就返回 null
        Map<String,String> base=new LinkedHashMap<>(); // 用 base 保存对应关系，保留插入顺序
        String root=null; // 暂时还没有找到原始对象
        for (String line:arm.lines) { // 逐行检查分支块的指令
            Matcher p=AT.matcher(line); // 尝试匹配数组地址
            if (p.matches() && p.group(1).equals(ptr)) root=p.group(3); // 若匹配到数组地址且 p 匹配出的第 1 项与 ptr 相同，就取第 3 组内容作为原始对象
        } // 对 line 的处理结束，继续看下一项
        if (root==null) return null; // root 还没确定时，返回 null
        for (String line:arm.predecessors.get(0).lines) { // 依次查看每个前驱，弄清从哪条边到达这里
            Matcher p=AT.matcher(line),r=READ32.matcher(line); // 分别匹配数组地址和整数读取
            if (p.matches()) base.put(p.group(1),p.group(3)); // 若匹配到数组地址，就在 base 中记录 p 匹配出的第 1 项对应 p 匹配出的第 3 项
            if (r.matches() && root.equals(base.get(r.group(2)))) return r.group(2); // 如果匹配到整数读取且 root 与匹配项对应的记录相同，就返回读取地址
        } // 对 line 的处理结束，继续看下一项
        return null; // 没有找到合适的结果，交给调用者尝试其他办法
    } // substitute 处理完毕

    boolean permits(BasicBlock arm,String ptr) { // 验证目标下标在该数组的安全范围内
        if (arrays.isEmpty()) return false; // 如果数组信息为空，就返回假
        Map<String,Address> locations=new HashMap<>(); // 建表记录访问的内存位置
        Map<String,Integer> sizes=new HashMap<>(); // 建表记录对象大小
        for (String line:arm.predecessors.get(0).lines) { // 依次查看每个前驱，弄清从哪条边到达这里
            collect(locations,line); // 建立指针与数组下标、大小之间的映射
            Matcher r=READ32.matcher(line),w=WRITE32.matcher(line); // 分别匹配整数读取和整数写入
            if (!r.matches() && !w.matches()) continue; // 如果没有匹配到整数读取且没有匹配到整数写入，就跳过这一项
            Address addr=locations.get(r.matches()?r.group(2):w.group(2)); // 查找访问的内存位置
            if (addr!=null) sizes.merge(addr.index,addr.size,Math::min); // 若 addr 已经有值，就更新 sizes 中的记录，同一个键的结果需要合并
        } // 对 line 的处理结束，继续看下一项
        for (String line:arm.lines) collect(locations,line); // 逐行检查分支块的指令，建立指针与数组下标、大小之间的映射
        Address target=locations.get(ptr); // 查找访问的内存位置，用 ptr 定位
        if (target==null || sizes.isEmpty()) return false; // 如果 target 还没确定或对象大小为空，就返回假
        if (sizes.containsKey(target.index)) return sizes.get(target.index)<=target.size; // 如果 sizes 中有 target.index，就提前返回
        Map<String,Span> ranges=new HashMap<>(); // 建表记录各个值的范围
        sizes.forEach((x,n)->ranges.put(x,new Span(0,n-1))); // 依次处理 sizes 中的每个条目
        for (String line:arm.lines) { // 逐行检查分支块的指令
            int at=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            if (at<0) continue; // 没有等号就没有新的定义，继续看下一条
            String rhs=line.substring(at+3); // 跳过等号和空格，只保留右侧的计算内容
            Matcher op=BINARY.matcher(rhs); // 按整数二元运算的格式匹配，提取运算符和左右两项
            if (!op.matches()) continue; // 如果没有匹配到整数二元运算，就跳过这一项
            String a=op.group(2),b=op.group(3); // 从匹配结果中分别取出左操作数、右操作数
            if ((!ranges.containsKey(a) && constant(a)==null) || // 检查所需名字是否已经登记
                    (!ranges.containsKey(b) && constant(b)==null)) continue; // 跳过本轮剩下的代码，继续下一轮
            Span range=Span.infer(ranges,rhs); // 推导算术、phi、select 和零扩展的区间
            if (range!=Span.FULL) ranges.put(line.substring(0,at),range); // 若 range 不等于 Span.FULL，就记下该结果的取值范围，供后续判断使用
        } // 对 line 的处理结束，继续看下一项
        Span result=ranges.get(target.index); // 查询 target.index 已经推算出的上下界
        return result!=null && result.lo()>=0 && result.hi()<target.size; // 检查取值范围和符号限制
    } // permits 处理完毕
} // ProvenRead 的定义到这里结束

final class ConditionalReads { // 按控制流来源拆开依赖条件的读取
    private static final Pattern PHI=Pattern.compile("(%\\w+) = phi i1 .+"); // 定义正则，后面用来识别布尔值合流
    private static final Pattern SELECT=Pattern.compile("select i1 (true|false|%\\w+), (i32|ptr) (\\S+), \\2 (\\S+)"); // 定义正则，后面用来识别条件选择
    private static final Pattern INDEX=Pattern.compile("(getelementptr \\[\\d+ x i32\\], ptr [^,]+, i32 0, i32 )(%\\w+)"); // 定义正则，后面用来识别下标
    private static final Pattern ID=Pattern.compile("%\\w+"); // 定义正则，后面用来识别寄存器名
    private final Optimizer gen; // 共用优化器的编号，复制指令时避免重名
    ConditionalReads(Optimizer gen) { this.gen=gen; } // 接入生成指令所需的上下文

    private record Edge(BasicBlock source,BasicBlock target,String flag) {} // 保存路径的起点、终点和条件值
    private boolean collect(BasicBlock join,List<Edge> paths,Set<BasicBlock> remove,Map<String,Integer> uses) { // 收集到达汇合点的路径和相关使用信息
        if (join.predecessors.size()!=2 || remove.size()>2) return false; // 如果汇合块的前驱并非恰好 2 个或准备删除的项的数量大于 2，就返回假
        for (BasicBlock p:join.predecessors) { // 依次查看每个前驱，弄清从哪条边到达这里
            String flag=edgeValue(join.lines.get(0),p.name); // 从 phi 中找出来自 p 的标签的值
            if (flag==null || remove.contains(p)) return false; // 如果 flag 还没确定或 remove 中有 p，就返回假
            if (!flag.startsWith("%")) { // 这里处理 flag 不是局部名字的情况
                if (!(flag.equals("true") || flag.equals("false"))) return false; // 如果不满足“flag 与真相同或 flag 与假相同”，就返回假
            } else if (p.lines.size()==2 && p.lines.get(0).startsWith(flag+" = phi i1 ") // 检查块中指令数量和结构
                    && terminator(p).equals("br label %"+join.name) && uses.getOrDefault(flag,0)==1) { // 确认前驱直接进入汇合块，并检查结果的使用次数
                remove.add(p); // 把 p 加入 remove
                if (!collect(p,paths,remove,uses)) return false; // 如果 collect 的检查未通过，就返回假
                continue; // 跳过本轮剩下的代码，继续下一轮
            } // 这个分支到这里结束
            paths.add(new Edge(p,join,flag)); // 收集不同的执行路径，留给后面统一处理
        } // 对 p 的处理结束，继续看下一项
        return true; // 返回真，表示这个条件成立
    } // collect 处理完毕

    private String type(String rhs) { // 识别可复制指令的结果类型
        if (rhs.startsWith("getelementptr ")) return "ptr"; // 如果这条指令是寻址，就返回 “ptr”
        if (rhs.startsWith("load i32, ptr ") || rhs.startsWith("add i32 ") || rhs.startsWith("sub i32 ")) return "i32"; // 检查指针及访问位置
        if (rhs.startsWith("icmp ")) return "i1"; // 如果 rhs 以“icmp”开头，就返回 “i1”
        Matcher pick=SELECT.matcher(rhs); // 尝试匹配条件选择
        return pick.matches()?pick.group(2):null; // 取第 2 组内容存入结果，条件不符就留空
    } // type 处理完毕

    private String cloneRhs(String rhs,List<String> lines,Map<String,String[]> choices) { // 复制右侧表达式，用路径条件简化地址选择
        Matcher pick=SELECT.matcher(rhs); // 尝试匹配条件选择
        if (pick.matches() && !pick.group(1).startsWith("%")) // 如果匹配到条件选择且 pick.group(1) 不是局部名字，就返回 pick 匹配的内容
            return pick.group(pick.group(1).equals("true")?3:4); // 返回 pick 匹配的内容
        Matcher gep=INDEX.matcher(rhs); // 尝试匹配下标
        if (gep.matches() && choices.containsKey(gep.group(2))) { // 匹配到下标且 choices 中有 gep 匹配出的第 2 项时进入这个分支
            String[] sel=choices.get(gep.group(2)); // 查找条件选择对应的值
            String a=null,b=null; // 预留两个位置，分别追踪来自不同路径的操作数
            for (String line:lines) { // 逐行扫描这段指令
                if (line.endsWith(" = "+gep.group(1)+sel[1])) a=line.substring(0,line.indexOf(' ')); // 检查匹配到的操作数是否符合要求，符合条件时从 line 截出后面要分析的部分
                if (line.endsWith(" = "+gep.group(1)+sel[2])) b=line.substring(0,line.indexOf(' ')); // 检查匹配到的操作数是否符合要求，符合条件时从 line 截出后面要分析的部分
            } // 对 line 的处理结束，继续看下一项
            if (a!=null && b!=null) return "select i1 "+sel[0]+", ptr "+a+", ptr "+b; // 如果 a 已经有值且 b 已经有值，就提前返回
        } // 这个分支到这里结束
        return rhs; // 返回原来的表达式
    } // cloneRhs 处理完毕

    boolean split(Map<String,BasicBlock> blocks,BasicBlock join) { // 验证拆分条件，重写各路径及汇合值
        if (join.lines.size()<4 || join.lines.size()>16 || join.predecessors.size()!=2) return false; // 如果汇合块的指令数少于 4 或汇合块有超过 16 条指令 或汇合块的前驱并非恰好 2 个，就放弃这次改写
        Matcher head=PHI.matcher(join.lines.get(0)); // 尝试匹配布尔值合流
        if (!head.matches()) return false; // 如果没有匹配到布尔值合流，就放弃这次改写
        String flag=head.group(1); // 取第 1 组内容作为条件标记
        boolean read=false,select=false; // 先假设没有读取和条件选择，扫描时再逐一确认
        Map<String,String> types=new LinkedHashMap<>(); // 建表记录变量类型
        types.put(flag,"i1"); // 记下变量类型，按 flag 查找
        List<String> body=join.lines.subList(1,join.lines.size()-1); // 单独取出末尾跳转之前的计算
        for (String line:body) { // 逐行扫描函数体
            if (line.startsWith("store i32 ")) continue; // 如果 line 以“store i32”开头，就跳过这一项
            int eq=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            if (eq<0) return false; // 如果这行没有定义新值，就放弃这次改写
            String rhs=line.substring(eq+3), kind=type(rhs); // 取出计算内容并识别结果类型，复制到其他路径时要保持类型一致
            if (kind==null) return false; // kind 还没确定时，放弃这次改写
            select|=rhs.startsWith("select i1 "+flag+", "); // 把这项标记合并到 select
            read|=rhs.startsWith("load i32, ptr "); // 把这项标记合并到 read
            types.put(line.substring(0,eq),kind); // 记下变量类型
        } // 对 line 的处理结束，继续看下一项
        if (!select || !read) return false; // 如果标记 select 为假或还没读过内存，就放弃这次改写
        Map<String,Integer> uses=new HashMap<>(); // 建表记录每个结果被使用的次数
        for (BasicBlock b:blocks.values()) for (String line:b.lines) { // 逐块逐行检查函数里的指令
            int eq=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
            Matcher refs=ID.matcher(eq<0?line:line.substring(eq+3)); // 准备找出这段文字里所有以 % 开头的名字
            while (refs.find()) uses.merge(refs.group(),1,Integer::sum); // 在这条指令里继续查找寄存器名
        } // 对 line 的处理结束，继续看下一项
        List<Edge> paths=new ArrayList<>(); // 准备存放不同的执行路径
        Set<BasicBlock> remove=new LinkedHashSet<>(), sources=new HashSet<>(); // 分别记录准备删除的项、各个来源
        if (!collect(join,paths,remove,uses)) return false; // 如果 collect 的检查未通过，就放弃这次改写
        int dynamic=0; // 把 dynamic 设为 0
        for (Edge edge:paths) { // 从不同的执行路径中逐个取出 edge
            BasicBlock p=edge.source; // 取出 edge.source，作为 p
            if (!sources.add(p) || p==join || remove.contains(p)) return false; // 如果 p 已经登记过或 p 等于 join 或 remove 中有 p，就放弃这次改写
            if (edge.flag.startsWith("%")) { // 这里处理 edge.flag 是局部名字的情况
                if (!terminator(p).equals("br label %"+edge.target.name) // 检查块末跳转是否符合预期
                        || p.lines.stream().filter(s->s.contains(" = load i32, ptr ")).count()<2) return false; // 未满足 split 的要求，交回调用者处理
                dynamic++; // 把 dynamic 加一
            } // 这个分支到这里结束
        } // 对 edge 的处理结束，继续看下一项
        if (dynamic!=1) return false; // 如果 dynamic 不等于 1，就放弃这次改写
        Matcher branch=COND.matcher(terminator(join)); // 尝试提取分支条件以及真、假两个去向
        String continuation=null; // 先用 null 表示 continuation 还没确定
        if (branch.matches() && !branch.group(2).equals(branch.group(3))) { // 匹配到条件跳转且真分支标签与假分支标签不同时进入这个分支
            for (int i=2;i<=3;i++) { // 循环变量 i 从 2 开始，i 不超过 3 时继续
                BasicBlock dest=blocks.get(branch.group(i)); // 按跳转目标找目标
                if (dest.lines.size()==1 && terminator(dest).matches("ret i32 -?\\d+")) { // 这里处理目标的指令正好有 1 条且 terminator(dest) 符合给定格式的情况
                    continuation=branch.group(5-i); // 从匹配结果中取出 branch 匹配的内容
                    break; // 退出这层循环，不再检查后面的项
                } // 这个分支到这里结束
            } // 本轮处理完，更新 i 再检查循环条件
        } // 这个分支到这里结束
        Map<String,List<String>> incoming=new LinkedHashMap<>(); // 建表记录各条来边带来的值
        for (String n:types.keySet()) incoming.put(n,new ArrayList<>()); // 依次检查变量类型中登记的名字，记下各条来边带来的值，按 n 查找
        for (Edge edge:paths) { // 从不同的执行路径中逐个取出 edge
            BasicBlock p=edge.source; // 取出 edge.source，作为 p
            if (terminator(p).equals("br label %"+edge.target.name)) p.lines.remove(p.lines.size()-1); // 检查块末跳转是否符合预期，符合条件时移除 p 的旧终结指令，为新跳转留位置
            else { // 不属于直接沿用的情况，就为这条来边单独生成计算
                BasicBlock trace=new BasicBlock("p6edge"+gen.fresh().substring(6)); // 新建保存 trace 路径指令的基本块
                blocks.put(trace.name,trace); // 把 trace 按标签加入块表
                p.lines.set(p.lines.size()-1,renameValues(terminator(p),Map.of("%"+edge.target.name,"%"+trace.name))); // 修改原指令引用的名字，保持定义和使用一致
                p=trace; // 把 trace 作为当前的 p
            } // 这个分支到这里结束
            Map<String,String> names=new LinkedHashMap<>(); // 建表记录原名和新值的对应关系
            Map<String,String[]> choices=new HashMap<>(); // 建表记录条件选择对应的值
            names.put(flag,edge.flag); // 登记替换关系，后面用 edge.flag 代替 flag
            for (String line:body) { // 逐行扫描函数体
                int eq=line.indexOf(" = "); // 找等号的位置，把结果名和右侧的计算分开
                if (eq<0) { p.lines.add(renameValues(line,names)); continue; } // 这行没有定义新值时，复制这条指令，同时换成当前路径的新名字，跳到下一轮
                String rhs=cloneRhs(renameValues(line.substring(eq+3),names),p.lines,choices); // 复制右侧表达式，用路径条件简化地址选择
                String n=rhs.contains(" ")?gen.emit(p.lines,rhs):rhs; // 按“rhs 中有 “””的判断结果选择 n 的取值
                names.put(line.substring(0,eq),n); // 记住原名字对应的新值，改写后续引用时直接查表
                Matcher pick=SELECT.matcher(rhs); // 尝试匹配条件选择
                if (pick.matches() && pick.group(2).equals("i32")) // 匹配到条件选择且 pick 匹配出的第 2 项与 “i32” 相同时，记下条件选择对应的值，按 n 查找
                    choices.put(n,new String[]{pick.group(1),pick.group(3),pick.group(4)}); // 记下条件选择对应的值，按 n 查找
            } // 对 line 的处理结束，继续看下一项
            for (String n:types.keySet()) incoming.get(n).add("[ "+names.get(n)+", %"+p.name+" ]"); // 依次检查变量类型中登记的名字，为 phi 补上当前来边的值和标签
            if (continuation==null) p.lines.add("br label %"+join.name); // 若 continuation 还没确定时，让当前块直接跳到 join
            else { // 剩余情况沿用这条路径可以直接取得的值
                names.put("%"+continuation,"%"+join.name); // 记住原名字对应的新值，改写后续引用时直接查表
                p.lines.add(renameValues(terminator(join),names)); // 复制这条指令，同时换成当前路径的新名字
            } // 这个分支到这里结束
        } // 对 edge 的处理结束，继续看下一项
        List<String> merged=new ArrayList<>(); // 准备存放合并后的指令
        for (var item:types.entrySet()) merged.add(item.getKey()+" = phi "+item.getValue()+" " // 逐项取出 types 里的键和对应的值，为每条来边列出对应的值，运行时只取其中一个
                +String.join(", ",incoming.get(item.getKey()))); // 把每条来边保存的值拼成新 phi 的输入
        merged.add(continuation==null?terminator(join):"br label %"+continuation); // 无条件跳到 continuation 块
        join.lines=merged; // 把整理后的指令写回 join 块
        for (BasicBlock b:remove) blocks.remove(b.name); // 从准备删除的项中逐个取出 b，从块表移除已被替代的 b 的标签
        return true; // 告诉调用者这次尝试成功了
    } // split 处理完毕
} // ConditionalReads 的定义到这里结束
