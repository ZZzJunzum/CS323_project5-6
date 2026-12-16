package impl;

import java.util.*;
import java.util.regex.*;
import static impl.IR.*;

// One context per module. The first pass exposes call sites. The second can change loop structure.
final class Optimizer {
    private int nextValue;
    final Map<String, Type> structs;
    Optimizer(int nextValue, Map<String, Type> structs) {
        this.nextValue = nextValue;
        this.structs = structs;
    }

    String temporary() { return "%v" + nextValue++; }

    final CallOptimizer calls = new CallOptimizer(this);
    final BranchOptimizer branches = new BranchOptimizer(this);
    final ControlFlow flow = new ControlFlow(this);
    final RangeAnalysis ranges = new RangeAnalysis(this);
    final Arithmetic math = new Arithmetic(this);
    final LoopOptimizer loops = new LoopOptimizer(this);
    final Vectorizer vectors = new Vectorizer(this);
    final Recurrences recurrences = new Recurrences(this);
    final LoopRotation rotation = new LoopRotation(this);

    int nextOptimized;
    DivisorVectors divisors;
    GuardedScan scans;
    private RecursionCache cache;
    MatrixLayout matrices;
    final Map<String,Span> privateLoads=new LinkedHashMap<>();
    final Map<String,Span> globalRanges=new LinkedHashMap<>();
    ScalarCalls scalarCalls;
    CompactStorage compact;

    String optimize(String module) {
        StringBuilder output = new StringBuilder();
        Map<String, CallOptimizer.InlineFunction> candidates = new LinkedHashMap<>();
        divisors=new DivisorVectors(this);
        scalarCalls=new ScalarCalls();
        compact=new CompactStorage();
        CallSpecializer specializer=new CallSpecializer(scalarCalls);
        cache=new RecursionCache();
        String[] lines = module.split("\n");
        ranges.boundGlobalArrays(lines);
        scans=new GuardedScan(this,lines);
        matrices=new MatrixLayout(this,lines);
        for (int i = 0; i < lines.length; i++) {
            output.append(lines[i]).append('\n');
            if (!lines[i].startsWith("define ")) continue;
            String header = lines[i];
            scans.sentinel.enter(header);
            matrices.enter(header);
            List<String> body = new ArrayList<>();
            while (!lines[++i].equals("}")) body.add(lines[i].trim());
            nextOptimized = 0;
            body = calls.splitRecordArrays(body);
            body = calls.splitAggregates(body);
            body = calls.localizeGlobals(body);
            String optimized = optimizeFunction(body, false);
            List<String> expanded = calls.inlineCalls(optimized, candidates);
            scalarCalls.register(header,expanded);
            expanded.replaceAll(specializer::rewrite);
            specializer.register(header,expanded,nextOptimized);
            calls.registerInline(header, String.join("\n",expanded), candidates);
            List<String> lowered=calls.loopifyTailCalls(header,expanded);

            if (!cache.reusableTree(header,lowered)) lowered=new LeafCalls(this).expand(header,lowered);

            optimized = optimizeFunction(lowered, true);
            String finalBody=cache.instrument(header,lowered,optimized);
            calls.registerShortLoop(header,finalBody);
            output.append(finalBody).append("}\n");
        }
        for (CallSpecializer.Copy copy:specializer.generated()) {
            nextOptimized=copy.fresh();
            scans.sentinel.enter(copy.header());
            matrices.enter(copy.header());
            output.append(copy.header()).append('\n');

            output.append(optimizeFunction(copy.lines(),true)).append("}\n");
        }
        String result=output.append(cache.definitions()).append(scalarCalls.definitions())
                .append(divisors.definitions()).append(scans.definitions()).toString();
        if (result.contains("call i32 @__spl_pow("))
            result=result.replace("call i32 @__spl_pow(","call i32 @p6.binary.pow(")+calls.powerHelper();
        return compact.apply(result);
    }

    private String optimizeFunction(List<String> body, boolean finish) {
        branches.reset();
        Map<String, String> aliases = new LinkedHashMap<>();
        Map<String, BasicBlock> blocks = new SsaBuilder().build(body, aliases);
        Map<String, Span> bounds = new LinkedHashMap<>();
        simplifyBranches(blocks, aliases, finish);
        if (finish) {
            optimizeLoops(blocks, aliases, bounds);
            lowerArithmetic(blocks, aliases, bounds);
        }
        reuseValues(blocks, aliases, finish);
        if (finish) finishControlFlow(blocks, aliases, bounds);
        return render(blocks);
    }

    private void simplifyBranches(Map<String,BasicBlock> blocks, Map<String,String> aliases,
            boolean finish) {
        flow.simplify(blocks.values(), aliases);
        flow.cleanControlFlow(blocks);
        flow.simplify(blocks.values(), aliases);
        calls.expandPowers(blocks.values());
        flow.simplify(blocks.values(), aliases);
        flow.eliminateDead(blocks.values());
        branches.collapseBranches(blocks,finish);
        if (finish) {
            for (int pass=0;pass<3;pass++) {
                int count=aliases.size();
                branches.forwardLoads(blocks,aliases);
                if (count==aliases.size()) break;
                flow.simplify(blocks.values(),aliases);
                flow.eliminateDead(blocks.values());
                branches.collapseBranches(blocks,true);
            }
        }
        flow.simplify(blocks.values(), aliases);

        if (!branches.initializedCells.isEmpty()) branches.padUpdates(blocks);

        flow.hoistInvariants(blocks,!finish);
        flow.simplify(blocks.values(), aliases);
    }

    private void optimizeLoops(Map<String,BasicBlock> blocks, Map<String,String> aliases,
            Map<String,Span> bounds) {
        branches.conditionalSteps(blocks.values());
        flow.simplify(blocks.values(), aliases);
        flow.eliminateDead(blocks.values());
        loops.normalizeLoopTests(blocks);
        flow.eliminateDead(blocks.values());
        rebuildPredecessors(blocks);

        LoopStorage storage=new LoopStorage(this,blocks);

        for (BasicBlock h:new ArrayList<>(blocks.values())) {
            if (h.predecessors.size()!=2 || h.lines.size()<3 || h.lines.size()>8) continue;
            Matcher br=COND.matcher(terminator(h));
            if (!br.matches()) continue;
            BasicBlock p=h.predecessors.get(h.predecessors.get(0).name.equals(br.group(2))?1:0);
            String first=flow.firstSuccessor(h,p);
            if (storage.promote(blocks,h,first)) rebuildPredecessors(blocks);
        }
        Map<String,Span> indices=ranges.countedRanges(blocks);
        ranges.boundArrayLoads(blocks,indices);

        matrices.ranges(blocks,privateLoads,indices);
        bounds.putAll(privateLoads);
        ranges.simplifyComparisons(blocks,aliases,bounds);
        rebuildPredecessors(blocks);
        ranges.exitRanges(blocks,bounds);
        QuotientRuns quotients=new QuotientRuns(this);
        for (BasicBlock h:blocks.values()) quotients.run(blocks,h);
        for (BasicBlock h:new ArrayList<>(blocks.values()))
            if (blocks.containsKey(h.name) && cache.outline(blocks,h)) rebuildPredecessors(blocks);

        PeriodicRuns runs=new PeriodicRuns(this);
        for (BasicBlock h:new ArrayList<>(blocks.values()))
            if (runs.run(blocks,h)) rebuildPredecessors(blocks);
        for (BasicBlock h:new ArrayList<>(blocks.values()))
            if (scans.run(blocks,h)) rebuildPredecessors(blocks);
        // Inspect scalar stores before widening the loops that initialize the same arrays.
        loops.transformLoops(blocks,bounds,true);
        loops.transformLoops(blocks,bounds,false);
        loops.peelDivisorLoops(blocks);
    }

    private void lowerArithmetic(Map<String,BasicBlock> blocks, Map<String,String> aliases,
            Map<String,Span> bounds) {
        flow.cleanControlFlow(blocks);
        flow.simplify(blocks.values(), aliases);
        flow.cleanControlFlow(blocks);
        math.remainderTests(blocks.values());
        flow.eliminateDead(blocks.values());
        ranges.inferBounds(blocks.values(),bounds);
        if (ranges.boundPhiChains(blocks.values(),bounds)) ranges.inferBounds(blocks.values(),bounds);

        math.combineRemainders(blocks.values(),bounds);
        math.oneCorrection(blocks.values(),bounds);
        ranges.refineArithmetic(blocks,bounds);

        math.lowerConstantDivision(blocks.values(),bounds);
        math.composeMaskedValues(blocks.values());
        math.reduceConstantMultiplication(blocks.values());
        flow.simplify(blocks.values(), aliases);
        ConditionalReads reads=new ConditionalReads(this);
        boolean split=false;
        rebuildPredecessors(blocks);
        for (BasicBlock join:new ArrayList<>(blocks.values())) {
            if (blocks.containsKey(join.name) && reads.split(blocks,join)) {
                rebuildPredecessors(blocks);
                split=true;
            }
        }
        if (split) {
            flow.eliminateDead(blocks.values());
            flow.simplify(blocks.values(),aliases);
        }
    }

    private void reuseValues(Map<String,BasicBlock> blocks, Map<String,String> aliases,
            boolean finish) {
        flow.eliminateCommonExpressions(blocks, aliases);
        if (!finish) branches.forwardLoads(blocks,aliases);
        flow.simplify(blocks.values(), aliases);
        if (finish) {
            MemoryFlow memory=new MemoryFlow(blocks.values());
            memory.across(blocks.values(),aliases);
            memory.forward(blocks.values(),aliases);
            flow.simplify(blocks.values(),aliases);
        }
        flow.eliminateDead(blocks.values());
    }

    private void finishControlFlow(Map<String,BasicBlock> blocks, Map<String,String> aliases,
            Map<String,Span> bounds) {
        rebuildPredecessors(blocks);
        ranges.useEdgeConstants(blocks);

        for (BasicBlock head:new ArrayList<>(blocks.values()))
            if (blocks.containsKey(head.name) && scans.sentinel.run(blocks,head,compact,bounds)) rebuildPredecessors(blocks);

        for (BasicBlock head:new ArrayList<>(blocks.values()))
            if (blocks.containsKey(head.name) && rotation.foldGuardedStore(blocks,head)) rebuildPredecessors(blocks);
        rotation.rotateLoops(blocks);
        flow.simplify(blocks.values(),aliases);
        flow.cleanControlFlow(blocks);
        flow.eliminateDead(blocks.values());
        flow.fusePhiEdges(blocks);
        rebuildPredecessors(blocks);
        flow.specializeEntry(blocks);
        flow.threadStops(blocks);

        if (!branches.discardSlots.isEmpty()) {
            branches.colocateScratch(blocks);
            flow.eliminateDead(blocks.values());
        }

        flow.groupLoadedSums(blocks.values());

        for (BasicBlock block:blocks.values())
            block.lines.replaceAll(line->scalarCalls.reuse(line,bounds));
        calls.insertShortLoops(blocks);
    }

    private String render(Map<String,BasicBlock> blocks) {
        StringBuilder output = new StringBuilder();
        for (BasicBlock block : blocks.values()) {
            output.append(block.name).append(":\n");
            for (String line : block.lines) output.append("  ").append(line).append('\n');
        }
        return output.toString();
    }

    String fresh() { return "%p6opt" + nextOptimized++; }

    String emit(List<String> lines, String rhs) {
        String name = fresh();
        lines.add(name + " = " + rhs);
        return name;
    }

}

// Promote private i32 slots. Record a phi before following backedges to terminate recursion.
final class SsaBuilder {
    private int nextPhi;

    Map<String, BasicBlock> build(List<String> body, Map<String, String> aliases) {
        Map<String, BasicBlock> blocks = new LinkedHashMap<>();
        Set<String> slots = new LinkedHashSet<>();
        BasicBlock current = null;
        for (String line : body) {
            if (line.endsWith(":")) {
                current = new BasicBlock(line.substring(0, line.length() - 1));
                blocks.put(current.name, current);
            } else {
                current.lines.add(line);
                Matcher slot = SLOT.matcher(line);
                if (slot.matches()) slots.add(slot.group(1));
            }
        }
        rebuildPredecessors(blocks);
        for (BasicBlock block : blocks.values()) {
            for (String line : block.lines) {
                Matcher store = STORE.matcher(line);
                if (store.matches() && slots.contains(store.group(2)))
                    block.finalValues.put(store.group(2), store.group(1));
            }
        }
        for (BasicBlock block : blocks.values()) {
            Map<String, String> values = new LinkedHashMap<>();
            List<String> kept = new ArrayList<>();
            for (String line : block.lines) {
                if (SLOT.matcher(line).matches()) continue;
                Matcher store = STORE.matcher(line);
                if (store.matches() && slots.contains(store.group(2))) {
                    values.put(store.group(2), store.group(1));
                    continue;
                }
                Matcher load = LOAD.matcher(line);
                if (load.matches() && slots.contains(load.group(2))) {
                    String slot = load.group(2);
                    String value = values.containsKey(slot) ? values.get(slot) : entryValue(block, slot);
                    aliases.put(load.group(1), value);
                    continue;
                }
                kept.add(line);
            }
            block.lines = kept;
        }
        for (BasicBlock block : blocks.values()) {
            List<String> lines = new ArrayList<>();
            for (Phi phi : block.phis) lines.add(phi.render());
            lines.addAll(block.lines);
            block.lines = lines;
        }
        return blocks;
    }

    private String entryValue(BasicBlock block, String slot) {
        if (block.entryValues.containsKey(slot)) return block.entryValues.get(slot);
        if (block.predecessors.isEmpty()) {
            block.entryValues.put(slot, "undef");
            return "undef";
        }
        Phi phi = new Phi("%p6phi" + nextPhi++);
        // Memoize before recursion. A loop can reach this very block again.
        block.entryValues.put(slot, phi.name);
        block.phis.add(phi);
        for (BasicBlock predecessor : block.predecessors) {
            String value = predecessor.finalValues.containsKey(slot)
                    ? predecessor.finalValues.get(slot) : entryValue(predecessor, slot);
            phi.inputs.put(predecessor.name, value);
        }
        return phi.name;
    }

}
