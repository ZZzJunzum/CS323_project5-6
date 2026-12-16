package impl;

import java.util.*;
import java.util.regex.*;
import static impl.IR.*;

// Canonicalize SSA values and repair predecessor lists after rewriting edges.
final class ControlFlow {
    private final Optimizer ir;
    ControlFlow(Optimizer ir) { this.ir = ir; }

    void groupLoadedSums(Collection<BasicBlock> blocks) {
        Map<String,Integer> uses=new LinkedHashMap<>();
        for (BasicBlock b:blocks) for (String line:b.lines) {
            int at=line.indexOf(" = ");
            Matcher tokens=REGISTER.matcher(at<0?line:line.substring(at+3));
            while (tokens.find()) uses.merge(tokens.group(),1,Integer::sum);
        }
        record Sum(String op,String start,String term) {}
        for (BasicBlock b:blocks) {
            Map<String,Sum> sums=new LinkedHashMap<>();
            Set<String> reads=new HashSet<>();
            for (String line:b.lines) {
                Matcher load=READ32.matcher(line);
                if (load.matches()) reads.add(load.group(1));
                int at=line.indexOf(" = ");
                if (at<0) continue;
                Matcher m=BINARY.matcher(line.substring(at+3));
                if (m.matches() && (m.group(1).equals("add") || m.group(1).equals("sub"))
                        && reads.contains(m.group(3)))
                    sums.put(line.substring(0,at),new Sum(m.group(1),m.group(2),m.group(3)));
            }
            if (sums.size()<3) continue;
            Set<String> skipped=new HashSet<>();
            Map<String,List<String>> replace=new LinkedHashMap<>();
            for (int i=b.lines.size()-1;i>=0;i--) {
                String line=b.lines.get(i);
                int at=line.indexOf(" = ");
                if (at<0) continue;
                String name=line.substring(0,at);
                Sum root=sums.get(name);
                if (root==null || skipped.contains(name)) continue;
                List<String> terms=new ArrayList<>(), interior=new ArrayList<>();
                terms.add(root.term);
                String acc=root.start;
                while (uses.getOrDefault(acc,0)==1 && sums.containsKey(acc)) {
                    Sum next=sums.get(acc);
                    if (!next.op.equals(root.op)) break;
                    interior.add(acc);
                    terms.add(next.term);
                    acc=next.start;
                }
                if (terms.size()<3) continue;
                skipped.addAll(interior);
                List<String> code=new ArrayList<>();
                while (terms.size()>1) {
                    List<String> layer=new ArrayList<>();
                    for (int j=0;j<terms.size();j+=2)
                        layer.add(j+1==terms.size()?terms.get(j):ir.emit(code,
                                "add i32 "+terms.get(j)+", "+terms.get(j+1)));
                    terms=layer;
                }
                code.add(name+" = "+root.op+" i32 "+acc+", "+terms.get(0));
                replace.put(name,code);
            }
            if (replace.isEmpty()) continue;
            List<String> out=new ArrayList<>();
            for (String s:b.lines) {
                int at=s.indexOf(" = ");
                String key=at<0?"":s.substring(0,at);
                if (replace.containsKey(key)) out.addAll(replace.get(key));
                else if (!skipped.contains(key)) out.add(s);
            }
            b.lines=out;
        }
    }

    private String canonical(String name, Map<String, String> aliases) {
        Set<String> visited = new HashSet<>();
        while (aliases.containsKey(name) && visited.add(name)) name = aliases.get(name);
        return name;
    }

    String replaceValues(String text, Map<String, String> aliases) {
        Matcher matcher = REGISTER.matcher(text);
        StringBuilder output = new StringBuilder();
        while (matcher.find()) matcher.appendReplacement(output, Matcher.quoteReplacement(canonical(matcher.group(), aliases)));
        matcher.appendTail(output);
        return output.toString();
    }

    private String trivialPhi(String name, String rhs) {
        Matcher input = INCOMING.matcher(rhs);
        String common = null;
        while (input.find()) {
            String value = input.group(1);
            if (value.equals(name)) continue;
            if (common != null && !common.equals(value)) return null;
            common = value;
        }
        return common == null ? "undef" : common;
    }

    private String fold(String rhs, Map<String, String> booleans) {
        Matcher extend = EXTEND.matcher(rhs);
        if (extend.matches()) {
            if (extend.group(1).equals("true")) return "1";
            if (extend.group(1).equals("false")) return "0";
        }
        Matcher compare = COMPARE.matcher(rhs);
        if (compare.matches()) {
            String op = compare.group(1), a = compare.group(2), b = compare.group(3);
            Integer x = constant(a), y = constant(b);
            if (x != null && y != null) {
                boolean result = switch (op) {
                    case "eq" -> x.intValue() == y.intValue();
                    case "ne" -> x.intValue() != y.intValue();
                    case "slt" -> x < y;
                    case "sle" -> x <= y;
                    case "sgt" -> x > y;
                    default -> x >= y;
                };
                return Boolean.toString(result);
            }
            if (op.equals("ne") && b.equals("0") && booleans.containsKey(a)) return booleans.get(a);
        }
        Matcher binary = BINARY.matcher(rhs);
        if (!binary.matches()) return rhs;
        String op = binary.group(1), a = binary.group(2), b = binary.group(3);
        Integer x = constant(a), y = constant(b);
        if (x != null && y != null) {
            if ((op.equals("sdiv") || op.equals("srem")) && (y == 0 || (x == Integer.MIN_VALUE && y == -1))) return rhs;
            if (op.equals("shl") && (y < 0 || y >= 32)) return rhs;
            int result = switch (op) {
                case "add" -> x + y;
                case "sub" -> x - y;
                case "mul" -> x * y;
                case "sdiv" -> x / y;
                case "srem" -> x % y;
                default -> x << y;
            };
            return Integer.toString(result);
        }
        if (op.equals("add")) {
            if (a.equals("0")) return b;
            if (b.equals("0")) return a;
        }
        if (op.equals("sub") && b.equals("0")) return a;
        if (op.equals("sdiv") && b.equals("1")) return a;
        if (op.equals("mul")) {
            if (a.equals("0") || b.equals("0")) return "0";
            if (a.equals("1")) return b;
            if (b.equals("1")) return a;
            if (x != null) { String swap = a; a = b; b = swap; y = x; }
            if (y != null && y > 0 && (y & (y - 1)) == 0)
                return "shl i32 " + a + ", " + Integer.numberOfTrailingZeros(y);
        }
        return rhs;
    }

    void simplify(Collection<BasicBlock> blocks, Map<String, String> aliases) {
        boolean changed;
        do {
            changed = false;
            Map<String, String> booleans = new LinkedHashMap<>();
            for (BasicBlock block : blocks) for (String line : block.lines) {
                int equals = line.indexOf(" = ");
                if (equals < 0) continue;
                Matcher extend = EXTEND.matcher(replaceValues(line.substring(equals + 3), aliases));
                if (extend.matches()) booleans.put(line.substring(0, equals), extend.group(1));
            }
            for (BasicBlock block : blocks) {
                Map<String, String> expressions = new LinkedHashMap<>();
                Map<String, String> memory = new LinkedHashMap<>();
                List<String> kept = new ArrayList<>();
                for (String line : block.lines) {
                    int equals = line.indexOf(" = ");
                    if (equals < 0) {
                        String rewritten = replaceValues(line, aliases);
                        if (rewritten.startsWith("store ")) {
                            memory.clear();
                            Matcher store = Pattern.compile("store (.+) ([^ ,]+), ptr (.+)").matcher(rewritten);
                            if (store.matches()) memory.put(store.group(1) + ", ptr " + store.group(3), store.group(2));
                        }
                        kept.add(rewritten);
                        continue;
                    }
                    String name = line.substring(0, equals);
                    String rhs = replaceValues(line.substring(equals + 3), aliases);
                    String replacement = rhs.startsWith("phi ") ? trivialPhi(name, rhs) : null;
                    if (rhs.startsWith("call ") && !ir.scalarCalls.accepts(rhs)) {
                        if (ir.scalarCalls.readOnly(rhs)) replacement=memory.putIfAbsent(rhs,name);
                        else memory.clear();
                    }
                    if (rhs.startsWith("load ")) replacement = memory.putIfAbsent(rhs.substring(5), name);
                    if (replacement == null) {
                        rhs = fold(rhs, booleans);
                        if (!rhs.contains(" ")) replacement = rhs;
                        else if (reusable(rhs) || ir.scalarCalls.accepts(rhs)) replacement = expressions.putIfAbsent(rhs, name);
                    }
                    if (replacement != null && !replacement.equals(name)) aliases.put(name, replacement);
                    else kept.add(name + " = " + rhs);
                }
                if (!kept.equals(block.lines)) changed = true;
                block.lines = kept;
            }
        } while (changed);
    }

    void threadStops(Map<String,BasicBlock> blocks) {
        int budget=128;
        for (BasicBlock head:new ArrayList<>(blocks.values())) {
            if (head.lines.size()<3 || head.lines.size()>12) continue;
            Matcher test=COND.matcher(terminator(head));
            String phi=head.lines.get(0);
            if (!phi.contains(" = phi i32 ") || !test.matches()) continue;
            String state=phi.substring(0,phi.indexOf(" = "));
            for (BasicBlock before:head.predecessors) {
                if (before==head || before.predecessors.size()!=1 || before.lines.size()<3
                        || !terminator(before).equals("br label %"+head.name)) continue;
                BasicBlock outer=before.predecessors.get(0);
                if (outer==head || outer==before) continue;
                String start=edgeValue(phi,before.name);
                String line=before.lines.get(before.lines.size()-2);
                if (start==null || !line.startsWith(start+" = select i1 ")) continue;
                Matcher pick=CHOICE.matcher(line.substring(start.length()+3));
                if (!pick.matches()) continue;
                boolean yes=constant(pick.group(2))!=null;
                String value=pick.group(yes?2:3),other=pick.group(yes?3:2);
                if (constant(value)==null || constant(other)!=null) continue;
                Map<String,String> values=new LinkedHashMap<>();
                values.put(state,value);
                for (int i=1;i<head.lines.size()-1;i++) {
                    String expr=head.lines.get(i);
                    int at=expr.indexOf(" = ");
                    if (at<1) { values.clear();break; }
                    String a=fold(renameValues(expr.substring(at+3),values),Map.of());
                    if (a.contains(" ") || a.startsWith("%")) { values.clear();break; }
                    values.put(expr.substring(0,at),a);
                }
                String flag=values.get(test.group(1));
                if (!"true".equals(flag) && !"false".equals(flag)) continue;
                BasicBlock end=blocks.get(test.group(flag.equals("true")?2:3));
                if (end==outer || end==head || end==before || end.predecessors.size()!=1
                        || end.lines.size()>Math.min(36,budget) || !terminator(end).equals("br label %"+outer.name)
                        || end.lines.stream().anyMatch(x->x.contains("phi ") || x.contains("alloca ")
                                || x.contains("call ") || x.contains("undef") || x.contains("poison"))) continue;
                if (outer.lines.stream().anyMatch(p->p.contains(" = phi ") && edgeValue(p,end.name)==null)) continue;
                if (!dominators(blocks).get(head.name).contains(outer.name)) continue;
                BasicBlock fast=new BasicBlock("p6stop"+ir.nextOptimized++);
                String cond=pick.group(1);
                values.put(cond,Boolean.toString(yes));
                Map<String,String> addresses=new LinkedHashMap<>();
                for (BasicBlock block:blocks.values()) for (String a:block.lines) {
                    int at=a.indexOf(" = getelementptr ");
                    if (at>0 && ARRAY_GEP.matcher(a.substring(at+3)).matches())
                        addresses.put(a.substring(0,at),a.substring(at+3));
                }
                String address=null,stored=null;
                for (int i=before.lines.size()-2;i>=0;i--) {
                    String a=before.lines.get(i);
                    if (a.contains("call ")) break;
                    if (!a.startsWith("store ")) continue;
                    Matcher write=WRITE32.matcher(a);
                    if (write.matches()) {
                        address=addresses.getOrDefault(write.group(2),write.group(2));
                        stored=write.group(1);
                        for (int j=i-1;j>=0;j--) {
                            String prev=before.lines.get(j);
                            if (!prev.startsWith(stored+" = select i1 "+cond+",")) continue;
                            Matcher sel=CHOICE.matcher(prev.substring(stored.length()+3));
                            if (sel.matches()) stored=sel.group(yes?2:3);
                            break;
                        }
                    }
                    break;
                }
                for (int i=0;i<end.lines.size()-1;i++) {
                    String expr=end.lines.get(i);
                    int at=expr.indexOf(" = ");
                    if (at<0) {
                        String write=renameValues(expr,values);
                        Matcher put=WRITE32.matcher(write);
                        if (put.matches() && ir.branches.discardSlots.contains(put.group(2))) continue;
                        address=null;
                        fast.lines.add(write);
                        continue;
                    }
                    String name=expr.substring(0,at);
                    String rhs=renameValues(expr.substring(at+3),values);
                    Matcher select=Pattern.compile("select i1 (true|false), (?:i32|ptr) ([^,]+), (?:i32|ptr) (\\S+)").matcher(rhs);
                    String v=select.matches()?select.group(select.group(1).equals("true")?2:3):fold(rhs,Map.of());
                    if (address!=null && v.startsWith("load i32, ptr ")) {
                        String from=v.substring("load i32, ptr ".length());
                        if (address.equals(addresses.getOrDefault(from,from))) v=stored;
                    }
                    values.put(name,v.contains(" ")?ir.emit(fast.lines,v):v);
                }
                fast.lines.add(terminator(end));
                for (int k=0;k<outer.lines.size();k++) {
                    String p=outer.lines.get(k);
                    if (!p.contains(" = phi ")) break;
                    String incoming=edgeValue(p,end.name);
                    outer.lines.set(k,p+", [ "+renameValues(incoming,values)+", %"+fast.name+" ]");
                }
                head.lines.set(0,phi.replace("[ "+start+", %"+before.name+" ]","[ "+other+", %"+before.name+" ]"));
                before.lines.set(before.lines.size()-1,"br i1 "+cond+", label %"+(yes?fast:head).name+
                        ", label %"+(yes?head:fast).name);
                Map<String,BasicBlock> ordered=new LinkedHashMap<>();
                for (BasicBlock b:blocks.values()) {
                    ordered.put(b.name,b);
                    if (b==before) ordered.put(fast.name,fast);
                }
                blocks.clear();
                blocks.putAll(ordered);
                budget-=end.lines.size();
                rebuildPredecessors(blocks);
                break;
            }
        }
        if (budget<128) eliminateDead(blocks.values());
    }

    void specializeEntry(Map<String,BasicBlock> blocks) {
        int budget=112;
        for (BasicBlock head:blocks.values()) {
            if (head.predecessors.size()<2 || head.lines.size()<3 || !COND.matcher(terminator(head)).matches()) continue;
            String phi=head.lines.get(0);
            if (!phi.contains(" = phi i32 ") || head.lines.get(1).contains(" = phi ")) continue;
            String state=phi.substring(0,phi.indexOf(" = "));
            for (BasicBlock before:head.predecessors) {
                if (before==head || !terminator(before).equals("br label %"+head.name)) continue;
                String seed=edgeValue(phi,before.name);
                if (seed==null || constant(seed)==null) continue;
                int snapshot=ir.nextOptimized;
                Map<String,String> values=new LinkedHashMap<>();
                List<String> code=new ArrayList<>();
                Set<String> seen=new HashSet<>();
                values.put(state,seed);
                int decided=0;
                BasicBlock b=head;
                String result=null;
                walk: while (b!=before && seen.size()<6 && seen.add(b.name)) {
                    for (int j=b==head?1:0;j<b.lines.size()-1;j++) {
                        String line=b.lines.get(j);
                        if (line.contains(" = phi ") || line.contains("alloca ") || line.contains("call ")
                                || line.contains("undef") || line.contains("poison")) break walk;
                        int at=line.indexOf(" = ");
                        if (at<0) {
                            if (!line.startsWith("store ")) break walk;
                            code.add(renameValues(line,values));
                            continue;
                        }
                        String rhs=renameValues(line.substring(at+3),values);
                        String simplified=fold(rhs,Map.of());
                        String v=simplified.contains(" ")?ir.emit(code,simplified):simplified;
                        values.put(line.substring(0,at),v);
                    }
                    if (code.size()>Math.min(budget,40)) break;
                    String end=terminator(b),to;
                    if (end.startsWith("br label %")) to=end.substring(10);
                    else {
                        Matcher test=COND.matcher(end);
                        if (!test.matches()) break;
                        String bit=values.get(test.group(1));
                        if (!"true".equals(bit) && !"false".equals(bit)) break;
                        to=test.group(bit.equals("true")?2:3);
                        decided++;
                    }
                    if (to.equals(head.name)) {
                        String next=edgeValue(phi,b.name);
                        if (next!=null && values.containsKey(next)) result=values.get(next);
                        break;
                    }
                    b=blocks.get(to);
                }
                if (decided<2 || result==null || result.equals(seed) || code.isEmpty()) {
                    ir.nextOptimized=snapshot;
                    continue;
                }
                String finalName=result;
                if (code.stream().noneMatch(t->t.startsWith(finalName+" = select i1 "))) {
                    ir.nextOptimized=snapshot;
                    continue;
                }
                budget-=code.size();
                before.lines.addAll(before.lines.size()-1,code);
                head.lines.set(0,phi.replace("[ "+seed+", %"+before.name+" ]","[ "+result+", %"+before.name+" ]"));
                break;
            }
        }
    }

    void fusePhiEdges(Map<String,BasicBlock> blocks) {
        rebuildPredecessors(blocks);
        outer: for (BasicBlock b:new ArrayList<>(blocks.values())) {
            if (b.predecessors.size()<2 || b.lines.size()<2 || !terminator(b).startsWith("br label %")) continue;
            BasicBlock to=blocks.get(terminator(b).substring(10));
            if (to==b || !to.lines.get(0).contains(" = phi ")) continue;
            for (BasicBlock p:b.predecessors)
                if (p==to || !terminator(p).equals("br label %"+b.name)) continue outer;
            Map<String,String> phis=new LinkedHashMap<>();
            for (String line:b.lines.subList(0,b.lines.size()-1)) {
                int eq=line.indexOf(" = phi ");
                if (eq<0) continue outer;
                phis.put(line.substring(0,eq),line);
            }
            List<String> replacement=new ArrayList<>();
            for (BasicBlock other:blocks.values()) {
                if (other==b) continue;
                for (String line:other.lines) {
                    String check=line;
                    if (other==to && line.contains(" = phi ")) {
                        String input=edgeValue(line,b.name);
                        if (input==null) continue outer;
                        String original="[ "+input+", %"+b.name+" ]";
                        check=line.replace(original,"");
                        List<String> from=new ArrayList<>();
                        for (BasicBlock p:b.predecessors) {
                            String value=phis.containsKey(input)?edgeValue(phis.get(input),p.name):input;
                            if (value==null || phis.containsKey(value)) continue outer;
                            from.add("[ "+value+", %"+p.name+" ]");
                        }
                        replacement.add(line.replace(original,String.join(", ",from)));
                    }
                    Matcher ref=REGISTER.matcher(check);
                    while (ref.find()) if (phis.containsKey(ref.group())) continue outer;
                }
            }
            for (int j=0;j<replacement.size();j++) to.lines.set(j,replacement.get(j));
            for (BasicBlock p:b.predecessors)
                p.lines.set(p.lines.size()-1,renameValues(terminator(p),Map.of("%"+b.name,"%"+to.name)));
            blocks.remove(b.name);
            rebuildPredecessors(blocks);
        }
    }

    void cleanControlFlow(Map<String, BasicBlock> blocks) {
        for (BasicBlock block : blocks.values()) {
            int last = block.lines.size() - 1;
            Matcher branch = Pattern.compile("br i1 (true|false), label %([^,]+), label %(.+)").matcher(block.lines.get(last));
            if (branch.matches()) block.lines.set(last, "br label %" + (branch.group(1).equals("true") ? branch.group(2) : branch.group(3)));
        }
        Set<String> reached = new LinkedHashSet<>();
        Deque<String> work = new ArrayDeque<>();
        work.push(blocks.keySet().iterator().next());
        while (!work.isEmpty()) {
            String name = work.pop();
            if (reached.add(name)) for (String next : successors(blocks.get(name))) work.push(next);
        }
        blocks.keySet().retainAll(reached);
        rebuildPredecessors(blocks);
        for (BasicBlock block : blocks.values()) {
            Set<String> predecessors = new HashSet<>();
            for (BasicBlock predecessor : block.predecessors) predecessors.add(predecessor.name);
            for (int i = 0; i < block.lines.size(); i++) {
                String line = block.lines.get(i);
                if (!line.contains(" = phi ")) continue;
                List<String> inputs = new ArrayList<>();
                Matcher input = INCOMING.matcher(line);
                while (input.find()) if (predecessors.contains(input.group(2))) inputs.add(input.group());
                block.lines.set(i, line.substring(0, line.indexOf('[')) + String.join(", ", inputs));
            }
        }
    }

    String firstSuccessor(BasicBlock header,BasicBlock entry) {
        Matcher branch=COND.matcher(terminator(header));
        if (!branch.matches()) return null;
        Map<String,String> first=new LinkedHashMap<>();
        for (String line:header.lines) {
            int eq=line.indexOf(" = ");
            if (eq<0) continue;
            String dest=line.substring(0,eq);
            if (line.contains(" = phi i32 ")) {
                String val=edgeValue(line,entry.name);
                if (val!=null) first.put(dest,val);
            } else if (dest.equals(branch.group(1))) {
                String condition=fold(renameValues(line.substring(eq+3),first),Map.of());
                if (condition.equals("true")) return branch.group(2);
                if (condition.equals("false")) return branch.group(3);
            }
        }
        return null;
    }

    void hoistInvariants(Map<String, BasicBlock> blocks,boolean chooseLayout) {
        rebuildPredecessors(blocks);
        Map<String, Set<String>> domination = dominators(blocks);
        Map<String, Set<String>> loops = new LinkedHashMap<>();
        for (BasicBlock latch : blocks.values()) for (String head : successors(latch)) {
            if (!domination.get(latch.name).contains(head)) continue;
            Set<String> loop = loops.computeIfAbsent(head, key -> new LinkedHashSet<>(List.of(head)));
            Deque<BasicBlock> work = new ArrayDeque<>();
            if (!latch.name.equals(head)) work.push(latch);
            while (!work.isEmpty()) {
                BasicBlock current = work.pop();
                if (loop.add(current.name)) for (BasicBlock predecessor : current.predecessors)
                    if (!predecessor.name.equals(head)) work.push(predecessor);
            }
        }
        if (chooseLayout) ir.matrices.apply(blocks,loops);
        MemoryFlow memory=new MemoryFlow(blocks.values());
        List<String> heads = new ArrayList<>(loops.keySet());
        heads.sort((a, b) -> Integer.compare(loops.get(a).size(), loops.get(b).size()));
        for (String head : heads) {
            Set<String> loop = loops.get(head);
            List<BasicBlock> outside = new ArrayList<>();
            for (BasicBlock predecessor : blocks.get(head).predecessors)
                if (!loop.contains(predecessor.name)) outside.add(predecessor);
            if (outside.size() != 1 || !successors(outside.get(0)).equals(List.of(head))) continue;
            BasicBlock preheader = outside.get(0);
            String entered=firstSuccessor(blocks.get(head),preheader);
            Set<String> writes=new HashSet<>();
            boolean unknownWrite=false;
            Set<String> loopDefinitions = new HashSet<>();
            for (String name : loop) for (String line : blocks.get(name).lines) {
                Matcher store=WRITE32.matcher(line);
                if (store.matches()) writes.add(store.group(2));
                else if (line.startsWith("store ") || (line.contains(" = call ")
                        && !ir.scalarCalls.readOnly(line.substring(line.indexOf(" = ")+3)))) unknownWrite=true;
                int equals = line.indexOf(" = ");
                if (equals >= 0) loopDefinitions.add(line.substring(0, equals));
            }
            boolean changed;
            do {
                changed = false;
                for (String name : loop) {
                    BasicBlock block = blocks.get(name);
                    List<String> kept = new ArrayList<>();
                    for (String line : block.lines) {
                        int equals = line.indexOf(" = ");
                        if (equals < 0) { kept.add(line); continue; }
                        String rhs = line.substring(equals + 3);
                        boolean invariant = safeArithmetic(rhs);
                        if ((name.equals(head) || name.equals(entered)) && ir.scalarCalls.accepts(rhs))
                            invariant=true;
                        if (!unknownWrite && (name.equals(head) || name.equals(entered))) {
                            if (rhs.startsWith("call ") && ir.scalarCalls.stable(rhs,memory,writes)) invariant=true;
                            Matcher load=READ32.matcher(line);
                            if (load.matches())
                                invariant=writes.stream().allMatch(p->memory.separate(p,load.group(2)));
                        }
                        Matcher use = REGISTER.matcher(rhs);
                        while (use.find()) if (loopDefinitions.contains(use.group())) invariant = false;
                        if (invariant) {
                            preheader.lines.add(preheader.lines.size() - 1, line);
                            loopDefinitions.remove(line.substring(0, equals));
                            changed = true;
                        } else kept.add(line);
                    }
                    block.lines = kept;
                }
            } while (changed);
        }
    }

    private String expressionKey(String rhs) {
        Matcher commutative = Pattern.compile("((?:add|mul|and|or|xor|icmp eq|icmp ne) i[0-9]+) ([^,]+), (.+)").matcher(rhs);
        if (commutative.matches() && commutative.group(2).compareTo(commutative.group(3)) > 0)
            return commutative.group(1) + " " + commutative.group(3) + ", " + commutative.group(2);
        return rhs;
    }

    void eliminateCommonExpressions(Map<String, BasicBlock> blocks, Map<String, String> aliases) {
        rebuildPredecessors(blocks);
        Map<String, Set<String>> domination = dominators(blocks);
        List<BasicBlock> order = new ArrayList<>(blocks.values());
        order.sort((a, b) -> Integer.compare(domination.get(a.name).size(), domination.get(b.name).size()));
        Map<String, Map<String, String>> available = new LinkedHashMap<>();
        for (BasicBlock block : order) {
            String parent = null;
            for (String name : domination.get(block.name)) {
                if (name.equals(block.name)) continue;
                if (parent == null || domination.get(name).size() > domination.get(parent).size()) parent = name;
            }
            Map<String, String> expressions = parent == null ? new LinkedHashMap<>()
                    : new LinkedHashMap<>(available.get(parent));
            List<String> kept = new ArrayList<>();
            for (String line : block.lines) {
                int equals = line.indexOf(" = ");
                if (equals < 0) { kept.add(replaceValues(line, aliases)); continue; }
                String name = line.substring(0, equals);
                String rhs = replaceValues(line.substring(equals + 3), aliases);
                String previous = reusable(rhs) || ir.scalarCalls.accepts(rhs)
                        ? expressions.putIfAbsent(expressionKey(rhs), name) : null;
                if (previous != null) aliases.put(name, canonical(previous, aliases));
                else kept.add(name + " = " + rhs);
            }
            block.lines = kept;
            available.put(block.name, expressions);
        }
    }

    private void addUses(String text, Set<String> live, Deque<String> work) {
        Matcher matcher = REGISTER.matcher(text);
        while (matcher.find()) if (live.add(matcher.group())) work.push(matcher.group());
    }

    void eliminateDead(Collection<BasicBlock> blocks) {
        Map<String, String> definitions = new LinkedHashMap<>();
        Set<String> live = new HashSet<>();
        Deque<String> work = new ArrayDeque<>();
        for (BasicBlock block : blocks) for (String line : block.lines) {
            int equals = line.indexOf(" = ");
            if (equals < 0) addUses(line, live, work);
            else {
                String name = line.substring(0, equals);
                String rhs = line.substring(equals + 3);
                definitions.put(name, rhs);
                if (rhs.startsWith("call ")) {
                    if (live.add(name)) work.push(name);
                }
            }
        }
        while (!work.isEmpty()) {
            String definition = definitions.get(work.pop());
            if (definition != null) addUses(definition, live, work);
        }
        for (BasicBlock block : blocks) block.lines.removeIf(line -> {
            int equals = line.indexOf(" = ");
            return equals >= 0 && !live.contains(line.substring(0, equals));
        });
    }
}

// A write invalidates every read whose address might alias it.
final class MemoryFlow {
    private static final Pattern GEP=Pattern.compile("(%\\w+) = getelementptr .+, ptr ([^,]+), .+");
    private static final Pattern OFFSET=Pattern.compile("(%\\w+) = getelementptr i32, ptr ([^,]+), i64 (-?\\d+)");
    private static final Pattern READ=Pattern.compile("(%\\w+) = load i32, ptr (\\S+)");
    private static final Pattern WRITE=Pattern.compile("store i32 ([^,]+), ptr (\\S+)");
    private static final Pattern PICK=Pattern.compile("(%\\w+) = select i1 (%\\w+), ptr ([^,]+), ptr (\\S+)");
    private record Pick(String condition,String left,String right) {}
    private record Location(String base, long index) {}
    private final Map<String,String> parent=new HashMap<>();
    private final Map<String,Location> relative=new HashMap<>();
    private final Set<String> local=new HashSet<>();

    private static final Pattern CELL=Pattern.compile("(%\\w+) = getelementptr \\[(\\d+) x i32\\], ptr (%\\w+), i32 0, i32 (\\S+)");
    private static boolean inside(BasicBlock block,String index,String size) {
        String key=index+" = ";
        for (String line:block.lines) if (line.startsWith(key)) {
            Matcher op=IR.BINARY.matcher(line.substring(key.length()));
            if (!op.matches()) return false;
            if (op.group(1).equals("srem") && op.group(3).equals(size)) return true;
            Integer n=IR.constant(op.group(3));
            return n!=null && op.group(2).equals(size) &&
                    ((op.group(1).equals("sub") && n>0) || (op.group(1).equals("add") && n<0));
        }
        if (block.predecessors.size()==1) {
            BasicBlock pred=block.predecessors.get(0);
            Matcher br=IR.COND.matcher(IR.terminator(pred));
            if (br.matches() && br.group(2).equals(block.name) && !br.group(3).equals(block.name)) {
                String test=br.group(1)+" = icmp ";
                return pred.lines.contains(test+"slt i32 "+index+", "+size)
                        || pred.lines.contains(test+"sgt i32 "+size+", "+index);
            }
        }
        return false;
    }

    private static boolean prefixOnly(Map<String,BasicBlock> blocks, String base,String cursor,
                                      String dest,String pointer,String select,String store) {
        Map<String,BasicBlock> reads=new LinkedHashMap<>();
        for (BasicBlock block:blocks.values()) for (String line:block.lines) {
            if (!line.contains(base)) continue;
            Matcher cell=CELL.matcher(line);
            if (cell.matches() && cell.group(3).equals(base)) {
                if (cell.group(1).equals(dest)) continue;
                if (!inside(block,cell.group(4),cursor)) return false;
                reads.put(cell.group(1),block);
                continue;
            }
            int a=line.indexOf(" = ");
            Matcher v=IR.REGISTER.matcher(a<0?line:line.substring(a+3));
            while (v.find()) if (v.group().equals(base)) return false;
        }
        int chosenUses=0;
        for (BasicBlock block:blocks.values()) for (String line:block.lines) {
            int a=line.indexOf(" = ");
            Matcher v=IR.REGISTER.matcher(a<0?line:line.substring(a+3));
            while (v.find()) {
                String name=v.group();
                if ((name.equals(dest) && !line.equals(select)) ||
                        (name.equals(pointer) && (!line.equals(store) || ++chosenUses!=1))) return false;
                if (reads.containsKey(name)) {
                    Matcher load=READ.matcher(line);
                    if (block!=reads.get(name) || !load.matches() || !load.group(2).equals(name)) return false;
                }
            }
        }
        return chosenUses==1;
    }

    static void appendStore(Map<String,BasicBlock> blocks,IR.Loop l,Set<String> scratch,int trips) {
        if (l.initial().size()!=2 || trips<=0 || scratch.isEmpty()) return;
        String count=null;
        for (String k:l.initial().keySet()) if (!k.equals(l.index())) count=k;
        if (count==null || !"0".equals(l.initial().get(count))) return;
        List<String> code=l.body().lines;
        for (int i=0;i+1<code.size();i++) {
            Matcher pick=PICK.matcher(code.get(i)),store=WRITE.matcher(code.get(i+1));
            if (!pick.matches() || !store.matches() || !pick.group(1).equals(store.group(2))) continue;
            boolean left=scratch.contains(pick.group(4));
            if (!left && !scratch.contains(pick.group(3))) continue;
            String dest=pick.group(left?3:4),flag=pick.group(2);
            String bump=" = select i1 "+flag+(left?", i32 1, i32 0":", i32 0, i32 1");
            boolean increases=false;
            for (String line:code) if (line.endsWith(bump)) {
                String increment=line.substring(0,line.length()-bump.length());
                String offset=l.next().get(count)+" = add i32 ";
                increases=code.contains(offset+count+", "+increment) || code.contains(offset+increment+", "+count);
                if (increases) break;
            }
            if (!increases) continue;
            for (String line:code) {
                Matcher loc=CELL.matcher(line);
                if (!loc.matches() || !loc.group(1).equals(dest) || !loc.group(4).equals(count)) continue;
                Integer n=IR.constant(loc.group(2));
                String base=loc.group(3);
                if (n==null || n<trips || !blocks.get("entry").lines.contains(base+" = alloca ["+n+" x i32]")) return;
                if (!prefixOnly(blocks,base,count,dest,pick.group(1),code.get(i),code.get(i+1))) return;
                code.set(i+1,"store i32 "+store.group(1)+", ptr "+dest);
                code.remove(i);
                return;
            }
        }
    }

    MemoryFlow(Collection<BasicBlock> blocks) {
        for (BasicBlock block:blocks) for (String line:block.lines) {
            int alloca=line.indexOf(" = alloca ");
            if (alloca>=0) local.add(line.substring(0,alloca));
            Matcher gep=GEP.matcher(line);
            if (!gep.matches()) continue;
            parent.put(gep.group(1),gep.group(2));
            Matcher m=OFFSET.matcher(line);
            if (m.matches()) {
                long delta=Long.parseLong(m.group(3));
                if (delta>=Integer.MIN_VALUE && delta<=Integer.MAX_VALUE)
                    relative.put(m.group(1),new Location(m.group(2),delta));
            }
        }
    }

    String root(String p) {
        while (parent.containsKey(p)) p=parent.get(p);
        return p;
    }

    boolean separate(String p, String q) {
        if (p.equals(q)) return false;
        Location a=relative.getOrDefault(p,new Location(p,0));
        Location b=relative.getOrDefault(q,new Location(q,0));
        if (a.base.equals(b.base) && a.index!=b.index) return true;
        String x=root(p), y=root(q);
        if (!object(x) || !object(y)) return false;
        return !x.equals(y) && (local.contains(x) || local.contains(y)
                || (x.startsWith("@") && y.startsWith("@")));
    }

    private boolean object(String p) {
        return local.contains(p) || p.startsWith("@") || p.startsWith("%arg");
    }

    private String reachingValue(BasicBlock at,String ptr) {
        String value=null;
        Set<BasicBlock> visited=new HashSet<>();
        Deque<BasicBlock> work=new ArrayDeque<>(at.predecessors);
        int budget=96;
        outer: while (!work.isEmpty()) {
            BasicBlock b=work.pop();
            if (b==at) return null;
            if (!visited.add(b)) continue;
            for (int j=b.lines.size()-1;j>=0;j--) {
                String line=b.lines.get(j);
                if (--budget==0 || line.startsWith(ptr+" = ") || line.contains(" = call ")) return null;
                if (line.startsWith("store ")) {
                    Matcher w=WRITE.matcher(line);
                    if (!w.matches()) return null;
                    if (w.group(2).equals(ptr)) {
                        String stored=w.group(1);
                        if (stored.equals("undef") || (value!=null && !value.equals(stored))) return null;
                        value=stored;
                        continue outer;
                    }
                    if (!separate(w.group(2),ptr)) return null;
                }
                Matcher read=READ.matcher(line);
                if (read.matches() && read.group(2).equals(ptr)) {
                    if (value!=null && !value.equals(read.group(1))) return null;
                    value=read.group(1);
                    continue outer;
                }
            }
            if (b.predecessors.isEmpty()) return null;
            work.addAll(b.predecessors);
        }
        return value;
    }

    void across(Collection<BasicBlock> blocks,Map<String,String> aliases) {
        Map<String,Integer> count=new HashMap<>();
        for (BasicBlock b:blocks) for (String s:b.lines) {
            Matcher read=READ.matcher(s);
            if (read.matches()) count.merge(read.group(2),1,Integer::sum);
            Matcher write=WRITE.matcher(s);
            if (write.matches()) count.merge(write.group(2),1,Integer::sum);
        }
        for (BasicBlock b:blocks) {
            Set<String> defined=new HashSet<>();
            for (String line:b.lines) {
                if (line.startsWith("store ") || line.contains(" = call ")) break;
                int eq=line.indexOf(" = ");
                if (eq>=0) defined.add(line.substring(0,eq));
                Matcher load=READ.matcher(line);
                if (!load.matches() || defined.contains(load.group(2)) || count.get(load.group(2))<2) continue;
                String old=reachingValue(b,load.group(2));
                if (old!=null) aliases.put(load.group(1),old);
            }
        }
    }

    void forward(Collection<BasicBlock> blocks, Map<String,String> aliases) {
        for (BasicBlock b:blocks) {
            Map<String,String> values=new HashMap<>();
            Map<String,Pick> choices=new HashMap<>();
            Map<String,Integer> pending=new HashMap<>();
            List<String> out=new ArrayList<>();
            for (String line:b.lines) {
                Matcher m=READ.matcher(line), w=WRITE.matcher(line);
                Matcher choice=PICK.matcher(line);
                if (choice.matches()) choices.put(choice.group(1),new Pick(choice.group(2),choice.group(3),choice.group(4)));
                if (m.matches()) {
                    String p=m.group(2);
                    String val=values.putIfAbsent(p,m.group(1));
                    if (val!=null && !val.equals("undef")) {
                        aliases.put(m.group(1),val);
                        continue;
                    }
                    Pick pick=choices.get(p);
                    if (pick!=null) {
                        String x=values.get(pick.left), y=values.get(pick.right);
                        if (x!=null && y!=null && !x.equals("undef") && !y.equals("undef")) {
                            out.add(m.group(1)+" = select i1 "+pick.condition+", i32 "+x+", i32 "+y);
                            continue;
                        }
                    }
                    pending.keySet().removeIf(q -> !separate(p,q));
                } else if (w.matches()) {
                    String p=w.group(2);
                    Integer earlier=pending.put(p,out.size());
                    if (earlier!=null) out.set(earlier,null);
                    values.keySet().removeIf(q -> !separate(p,q));
                    values.put(p,w.group(1));
                } else if (line.contains(" = call ") || line.startsWith("store ") || line.contains(" = load ")) {
                    pending.clear();
                    values.clear();
                }
                out.add(line);
            }
            out.removeIf(Objects::isNull);
            b.lines=out;
        }
    }
}

final class LoopStorage {
    private final Optimizer ir;
    private final MemoryFlow flow;
    private final BasicBlock entry;
    private String scratch;
    LoopStorage(Optimizer generator,Map<String,BasicBlock> blocks) {
        ir=generator;
        flow=new MemoryFlow(blocks.values());
        entry=blocks.get("entry");
    }

    private record Access(boolean write,String ptr,String value,String text) {}
    private record Plan(Access read,Access write) {}

    private boolean shortLimit(BasicBlock before,Map<String,String> initial,String expression) {
        Matcher cmp=COMPARE.matcher(expression);
        if (!cmp.matches() || !(cmp.group(1).equals("slt") || cmp.group(1).equals("sle"))
                || !"0".equals(initial.get(cmp.group(2)))) return false;
        String prefix=cmp.group(3)+" = ";
        for (String line:before.lines) if (line.startsWith(prefix)) {
            Matcher op=BINARY.matcher(line.substring(prefix.length()));
            if (!op.matches() || !op.group(1).equals("srem")) return false;
            Integer d=constant(op.group(3));
            return d!=null && Math.abs((long)d)<=16;
        }
        return false;
    }

    private String guarded(String ptr,String flag,List<String> pre) {
        if (flag==null) return ptr;
        if (scratch==null) {
            scratch=ir.fresh();
            entry.lines.add(0,"store i32 0, ptr "+scratch);
            entry.lines.add(0,scratch+" = alloca i32");
        }
        return ir.emit(pre,"select i1 "+flag+", ptr "+ptr+", ptr "+scratch);
    }

    boolean promote(Map<String,BasicBlock> blocks,BasicBlock h,String knownFirst) {
        int last=h.lines.size()-2;
        if (last<1 || last>6 || h.predecessors.size()!=2) return false;
        Matcher br=COND.matcher(terminator(h));
        if (!br.matches()) return false;
        BasicBlock body=blocks.get(br.group(2)), exit=blocks.get(br.group(3));
        if (body==exit || body==h || exit==h || body.predecessors.size()!=1 || body.lines.size()>36
                || !terminator(body).equals("br label %"+h.name) || !h.predecessors.contains(body)) return false;
        BasicBlock from=h.predecessors.get(h.predecessors.get(0)==body?1:0);
        if (from==h || from==exit || !terminator(from).equals("br label %"+h.name)) return false;
        if (knownFirst!=null && !knownFirst.equals(body.name)) return false;
        List<Access> memory=new ArrayList<>();
        while (last>0) {
            Matcher r=READ32.matcher(h.lines.get(last));
            if (!r.matches()) break;
            memory.add(new Access(false,r.group(2),r.group(1),h.lines.get(last--)));
        }
        int headerReads=memory.size();
        if (last<1 || headerReads>2) return false;
        String test=h.lines.get(last),prefix=br.group(1)+" = ";
        if (!test.startsWith(prefix) || !COMPARE.matcher(test.substring(prefix.length())).matches()) return false;
        Map<String,String> init=new LinkedHashMap<>();
        for (int i=0;i<last;i++) {
            String line=h.lines.get(i);
            int at=line.indexOf(" = phi i32 ");
            if (at<0) return false;
            String x=edgeValue(line,from.name);
            if (x==null || x.equals("undef")) return false;
            init.put(line.substring(0,at),x);
        }

        Set<String> local=new HashSet<>(init.keySet());
        List<String> readers=new ArrayList<>();
        boolean division=false;
        for (String line:body.lines.subList(0,body.lines.size()-1)) {
            if (line.contains(" = srem ") || line.contains(" = sdiv ")) division=true;
            Matcher r=READ32.matcher(line),w=WRITE32.matcher(line);
            int at=line.indexOf(" = ");
            if (at>=0) local.add(line.substring(0,at));
            if (r.matches()) memory.add(new Access(false,r.group(2),r.group(1),line));
            else if (w.matches()) memory.add(new Access(true,w.group(2),w.group(1),line));
            else if (at<0 || line.contains(" = load ") || line.contains(" = phi ")) return false;
            else if (line.contains(" = call ")) {
                String rhs=line.substring(at+3);
                if (!ir.scalarCalls.readOnly(rhs)) return false;
                if (!ir.scalarCalls.accepts(rhs)) readers.add(rhs);
            }
        }
        List<Plan> plans=new ArrayList<>();
        outer: for (int i=0;i<memory.size();i++) {
            Access r=memory.get(i);
            if (r.write || local.contains(r.ptr) || r.ptr.equals("undef")) continue;
            for (String call:readers)
                if (!ir.scalarCalls.stable(call,flow,List.of(r.ptr))) continue outer;
            Access update=null;
            for (int j=0;j<memory.size();j++) {
                Access other=memory.get(j);
                if (j==i) continue;
                if (r.ptr.equals(other.ptr)) {
                    if (j<i || !other.write || update!=null) continue outer;
                    update=other;
                } else if (other.write && !flow.separate(r.ptr,other.ptr)) continue outer;
            }
            if (update!=null) for (Access other:memory)
                if (other!=r && other!=update && !flow.separate(r.ptr,other.ptr)) continue outer;
            if (update==null && i>=headerReads && division) continue;
            plans.add(new Plan(r,update));
            if (plans.size()==2) break;
        }
        if (plans.isEmpty() || plans.size()<headerReads) return false;
        for (int i=0;i<headerReads;i++) if (plans.get(i).read!=memory.get(i)) return false;
        if (knownFirst==null && shortLimit(from,init,test.substring(prefix.length()))) return false;
        List<String> pre=from.lines;
        String end=pre.remove(pre.size()-1);
        String flag=knownFirst==null && plans.size()>headerReads
                ? ir.emit(pre,renameValues(test.substring(prefix.length()),init)) : null;
        List<String> commit=new ArrayList<>();
        for (Plan plan:plans) {
            Access r=plan.read,w=plan.write;
            boolean inHeader=h.lines.remove(r.text);
            String ptr=guarded(r.ptr,inHeader?null:flag,pre);
            if (!inHeader) body.lines.remove(r.text);
            if (w==null) pre.add(r.value+" = load i32, ptr "+ptr);
            else {
                String first=ir.emit(pre,"load i32, ptr "+ptr);
                body.lines.remove(w.text);
                h.lines.add(0,r.value+" = phi i32 [ "+first+", %"+from.name+" ], [ "+w.value+", %"+body.name+" ]");
                commit.add("store i32 "+r.value+", ptr "+ptr);
            }
        }
        pre.add(end);
        if (!commit.isEmpty()) {
            BasicBlock out=new BasicBlock("p6flush"+ir.fresh().substring(6));
            out.lines.addAll(commit);
            out.lines.add("br label %"+exit.name);
            h.lines.set(h.lines.size()-1,renameValues(terminator(h),Map.of("%"+exit.name,"%"+out.name)));
            for (int j=0;j<exit.lines.size() && exit.lines.get(j).contains(" = phi ");j++)
                exit.lines.set(j,exit.lines.get(j).replace(", %"+h.name+" ]",", %"+out.name+" ]"));
            blocks.put(out.name,out);
        }
        return true;
    }
}
