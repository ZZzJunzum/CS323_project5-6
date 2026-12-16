package impl;

import java.util.*;
import java.util.regex.*;
import static impl.IR.*;

// Replace a diamond only when the inactive path cannot introduce a trap or an observable effect.
final class BranchOptimizer {
    private final Optimizer ir;
    BranchOptimizer(Optimizer ir) { this.ir = ir; }

    boolean speculatable(BasicBlock b) {
        if (b.predecessors.size() != 1 || b.lines.size() > 16) return false;
        for (String line : b.lines.subList(0,b.lines.size()-1)) {
            int at = line.indexOf(" = ");
            if (at < 0) return false;
            String rhs = line.substring(at + 3);
            if (!safeArithmetic(rhs)) return false;
        }
        return true;
    }

    private List<String> guardedArithmetic(BasicBlock arm,String flag,boolean left,boolean allow,ProvenRead witness) {
        if (arm.predecessors.size()!=1 || arm.lines.size()>16) return null;
        List<String> out=new ArrayList<>();
        Map<String,String> nonzero=new LinkedHashMap<>();
        for (String line:arm.lines.subList(0,arm.lines.size()-1)) {
            int eq=line.indexOf(" = ");
            if (eq<0) return null;
            String rhs=line.substring(eq+3);
            if (safeArithmetic(rhs)) { out.add(line); continue; }
            Matcher read=READ32.matcher(line);
            if (allow && read.matches() && witness.permits(arm,read.group(2))) {
                if (witness.slowFeedback(arm)) return null;
                out.add(line);
                continue;
            }
            if (allow && read.matches() && witness.feedsDivisions(arm)) return null;
            if (allow && read.matches()) {
                String ptr=read.group(2),safe=witness.substitute(arm,ptr);
                if (safe==null) return null;
                String chosen=ir.emit(out,"select i1 "+flag+", ptr "+(left?ptr:safe)+", ptr "+(left?safe:ptr));
                out.add(read.group(1)+" = load i32, ptr "+chosen);
                continue;
            }
            Matcher op=BINARY.matcher(rhs);
            if (!allow || arm.lines.size()>5 || !op.matches()
                    || !(op.group(1).equals("sdiv") || op.group(1).equals("srem")) || !op.group(3).startsWith("%"))
                return null;
            String guard=nonzero.computeIfAbsent(op.group(3),d->ir.emit(out,
                    "select i1 "+flag+", i32 "+(left?d:"1")+", i32 "+(left?"1":d)));
            out.add(line.substring(0,eq)+" = "+op.group(1)+" i32 "+op.group(2)+", "+guard);
        }
        return out;
    }

    private void absorb(Map<String,BasicBlock> blocks, BasicBlock b, BasicBlock child, List<String> tail) {
        b.lines.remove(b.lines.size()-1);
        b.lines.addAll(tail);
        for (String succ : successors(b)) {
            List<String> lines = blocks.get(succ).lines;
            for (int i=0; i<lines.size() && lines.get(i).contains(" = phi "); i++)
                lines.set(i, lines.get(i).replace(", %" + child.name + " ]", ", %" + b.name + " ]"));
        }
        blocks.remove(child.name);
    }

    private Map<String,String> knownMemory(BasicBlock block, Map<String,String> initial, Map<String,String> aliases) {
        Map<String,String> known = new LinkedHashMap<>(initial);
        for (String line : block.lines) {
            if (line.contains(" = call ") || line.startsWith("store ")) {
                known.clear();
                Matcher write=WRITE32.matcher(line);
                if (write.matches()) known.put(write.group(2),write.group(1));
                continue;
            }
            Matcher read=READ32.matcher(line);
            if (!read.matches()) continue;
            String earlier=known.putIfAbsent(read.group(2),read.group(1));
            if (earlier!=null && aliases!=null && !earlier.equals(read.group(1)))
                aliases.put(read.group(1),earlier);
        }
        return known;
    }

    void forwardLoads(Map<String,BasicBlock> blocks, Map<String,String> aliases) {
        Map<String,Map<String,String>> exit=new LinkedHashMap<>();
        for (BasicBlock b:blocks.values()) {
            Map<String,String> start=b.predecessors.size()==1
                    ? exit.getOrDefault(b.predecessors.get(0).name,Map.of()) : Map.of();
            exit.put(b.name,knownMemory(b,start,aliases));
        }
    }

    private void factorBranchPrefix(Map<String,BasicBlock> blocks, BasicBlock parent, BasicBlock yes, BasicBlock no) {
        if (yes.predecessors.size()!=1 || no.predecessors.size()!=1) return;
        Map<String,String> rename=new LinkedHashMap<>();
        while (yes.lines.size()>1 && no.lines.size()>1) {
            String a=yes.lines.get(0), b=no.lines.get(0);
            int i=a.indexOf(" = "), j=b.indexOf(" = ");
            if (i<0 || j<0) break;
            String rhs=a.substring(i+3);
            if (!reusable(rhs) && !rhs.startsWith("load i32, ptr ")) break;
            if (!rhs.equals(renameValues(b.substring(j+3),rename))) break;
            rename.put(b.substring(0,j),a.substring(0,i));
            parent.lines.add(parent.lines.size()-1,yes.lines.remove(0));
            no.lines.remove(0);
        }
        if (rename.isEmpty()) return;
        for (BasicBlock block:blocks.values())
            block.lines.replaceAll(line->renameValues(line,rename));
    }

    private int storeSuffix(BasicBlock b) {
        int n=b.lines.size()-1;
        while (n>0 && WRITE32.matcher(b.lines.get(n-1)).matches()) n--;
        return b.lines.size()-1-n;
    }

    private String scratch;
    final Set<String> discardSlots=new HashSet<>();
    final Set<String> initializedCells=new HashSet<>();
    private final Set<String> padOnly=new HashSet<>();

    void reset() {
        discardSlots.clear();
        initializedCells.clear();
        padOnly.clear();
    }

    private void sinkStores(BasicBlock block) {
        List<String> stores=new ArrayList<>(), other=new ArrayList<>();
        for (String line:block.lines.subList(0,block.lines.size()-1)) {
            if (WRITE32.matcher(line).matches()) {stores.add(line);continue;}
            int eq=line.indexOf(" = ");
            if (!stores.isEmpty() && (eq<0 || !safeArithmetic(line.substring(eq+3)))) return;
            other.add(line);
        }
        if (stores.isEmpty()) return;
        other.addAll(stores);
        other.add(terminator(block));
        block.lines=other;
    }

    private boolean coalesceReads(BasicBlock parent, BasicBlock yes, BasicBlock no, String cond, String target) {
        List<String> lines=new ArrayList<>(), addresses=new ArrayList<>(), values=new ArrayList<>();
        for (BasicBlock branch:List.of(yes,no)) {
            String loaded=null;
            for (String line:branch.lines.subList(0,branch.lines.size()-2)) {
                Matcher read=READ32.matcher(line);
                if (read.matches()) {
                    if (loaded!=null) return false;
                    loaded=read.group(1);
                    values.add(loaded);
                    addresses.add(read.group(2));
                    continue;
                }
                int eq=line.indexOf(" = ");
                if (eq<0 || !safeArithmetic(line.substring(eq+3))) return false;
                if (loaded!=null) {
                    Matcher use=REGISTER.matcher(line);
                    while (use.find()) if (use.group().equals(loaded)) return false;
                }
                lines.add(line);
            }
            Matcher write=WRITE32.matcher(branch.lines.get(branch.lines.size()-2));
            if (loaded==null || !write.matches() || !write.group(1).equals(loaded)) return false;
        }
        String at=ir.emit(lines,"select i1 "+cond+", ptr "+addresses.get(0)+", ptr "+addresses.get(1));
        lines.add(values.get(0)+" = load i32, ptr "+at);
        lines.add(values.get(1)+" = add i32 "+values.get(0)+", 0");
        lines.add("store i32 "+values.get(0)+", ptr "+target);
        parent.lines.addAll(parent.lines.size()-1,lines);
        yes.lines.subList(0,yes.lines.size()-1).clear();
        no.lines.subList(0,no.lines.size()-1).clear();
        return true;
    }

    private boolean mergeReadUpdate(Map<String,BasicBlock> blocks,BasicBlock parent,BasicBlock yes,BasicBlock no,
                                    String cond) {
        boolean left=no.lines.size()==1;
        BasicBlock active=left?yes:no, idle=left?no:yes;
        if (idle.lines.size()!=1 || active.lines.size()<3 || active.lines.size()>9
                || active.predecessors.size()!=1 || idle.predecessors.size()!=1
                || !terminator(idle).startsWith("br label %") || !terminator(active).equals(terminator(idle))) return false;
        Matcher write=WRITE32.matcher(active.lines.get(active.lines.size()-2));
        if (!write.matches()) return false;
        BasicBlock join=blocks.get(terminator(idle).substring(10));
        if (join==parent || join==active || join==idle || join.predecessors.size()!=2) return false;
        String p=write.group(2), old=null, address=null;
        List<String> code=new ArrayList<>(active.lines.subList(0,active.lines.size()-2));
        for (String line:code) {
            Matcher read=READ32.matcher(line);
            if (read.matches() && read.group(2).equals(p) && old==null) {old=read.group(1);continue;}
            int eq=line.indexOf(" = ");
            if (eq<0 || !safeArithmetic(line.substring(eq+3))) return false;
            if (line.startsWith(p+" = getelementptr ")) address=line.substring(eq+3);
        }
        if (old==null) return false;
        String equivalent=null;
        for (int j=0;j<join.lines.size();j++) {
            String line=join.lines.get(j);
            Matcher later=READ32.matcher(line);
            if (later.matches() && (later.group(2).equals(p) || later.group(2).equals(equivalent))) {
                String chosen=ir.emit(code,"select i1 "+cond+", i32 "
                        +(left?write.group(1):old)+", i32 "+(left?old:write.group(1)));
                code.add("store i32 "+chosen+", ptr "+p);
                join.lines.set(j,later.group(1)+" = add i32 "+chosen+", 0");
                parent.lines.addAll(parent.lines.size()-1,code);
                active.lines.subList(0,active.lines.size()-1).clear();
                return true;
            }
            int eq=line.indexOf(" = ");
            if (eq<0 || !safeArithmetic(line.substring(eq+3))) return false;
            if (line.substring(eq+3).equals(address)) equivalent=line.substring(0,eq);
        }
        return false;
    }

    private boolean frequentUpdate(BasicBlock parent,String flag,boolean activeTrue,BasicBlock active) {
        for (String s:parent.lines) if (s.startsWith(flag+" = icmp ")) {
            Matcher cmp=COMPARE.matcher(s.substring(flag.length()+3));
            if (!cmp.matches() || !cmp.group(1).startsWith("s")) return false;
            boolean left=constant(cmp.group(3))!=null;
            Integer c=constant(cmp.group(left?3:2));
            if (c==null) return false;
            String rem=cmp.group(left?2:3);
            boolean nonnegative=cmp.group(1).equals(left?"sge":"sle");
            boolean negative=cmp.group(1).equals(left?"slt":"sgt");
            if (c==0 && (activeTrue?nonnegative:negative)) {
                for (String a:active.lines) {
                    int cut=a.indexOf(" = getelementptr ");
                    if (cut<1) continue;
                    Matcher array=ARRAY_GEP.matcher(a.substring(cut+3));
                    if (!array.matches() || !rem.equals(array.group(3))) continue;
                    Integer size=constant(array.group(1).substring(1,array.group(1).indexOf(' ')));
                    for (String line:parent.lines) if (line.startsWith(rem+" = sub i32 ")) {
                        Integer shift=constant(line.substring(line.lastIndexOf(", ")+2));
                        if (shift==null || size==null || shift<=0) continue;
                        boolean divide=active.lines.stream().anyMatch(t->t.contains(" = srem ") || t.contains(" = sdiv "));
                        return shift*(divide?3L:2L)<=size;
                    }
                }
            }
            for (String line:parent.lines) if (line.startsWith(rem+" = srem i32 ")) {
                Integer m=constant(line.substring(line.lastIndexOf(", ")+2));
                if (m==null || m<=0) return false;
                boolean less=cmp.group(1).startsWith("sl")==left;
                int ties=cmp.group(1).endsWith("e")?1:0;
                long accepted=less?(long)c+ties:(long)m-1-c+ties;
                if (!activeTrue) accepted=m-accepted;
                boolean costly=active.lines.stream().anyMatch(t->t.contains(" = srem ") || t.contains(" = sdiv "));
                return costly?4*accepted>=3L*m:8*accepted>=3L*m;
            }
        }
        return false;
    }

    private boolean conditionalUpdate(BasicBlock entry,BasicBlock parent,BasicBlock active,
                                      BasicBlock idle,String cond,boolean yes) {
        if (active.lines.size()<4 || active.lines.size()>7 || idle.lines.size()>3 || !speculatable(idle))
            return false;
        if (!frequentUpdate(parent,cond,yes,active)) return false;

        Matcher store=WRITE32.matcher(active.lines.get(active.lines.size()-2));
        if (!store.matches()) return false;
        String ptr=store.group(2);
        if (ptr.equals("undef") || store.group(1).equals("undef")) return false;
        List<String> code=new ArrayList<>();
        String address=null, cell=null;
        for (String line:active.lines.subList(0,active.lines.size()-2)) {
            Matcher read=READ32.matcher(line);
            if (read.matches()) {
                if (address!=null || !read.group(2).equals(ptr)) return false;
                cell=ir.fresh();
                address=ir.emit(code,"select i1 "+cond+", ptr "+(yes?ptr:cell)+", ptr "+(yes?cell:ptr));
                code.add(read.group(1)+" = load i32, ptr "+address);
            } else {
                int eq=line.indexOf(" = ");
                if (eq<0 || !safeArithmetic(line.substring(eq+3)) || line.contains("undef") || line.contains("poison"))
                    return false;
                code.add(line);
            }
        }
        if (cell==null) return false;
        if (active.lines.stream().anyMatch(t->t.contains(" = srem "))
                && parent.lines.stream().anyMatch(t->t.startsWith(cond+" = icmp ")
                        && (t.endsWith(", 0") || t.contains(" i32 0, ")))) padOnly.add(cell);

        initializedCells.add(cell);
        entry.lines.add(0,cell+" = alloca i32");
        entry.lines.add(1,"store i32 0, ptr "+cell);
        code.add("store i32 "+store.group(1)+", ptr "+address);
        parent.lines.addAll(parent.lines.size()-1,code);
        active.lines.subList(0,active.lines.size()-1).clear();
        return true;
    }

    private void mergeGuardedWrite(BasicBlock entry,BasicBlock parent,BasicBlock yes,BasicBlock no,String condition) {
        if (yes.predecessors.size()!=1 || no.predecessors.size()!=1 || yes.lines.size()+no.lines.size()>12
                || !terminator(yes).startsWith("br label %") || !terminator(yes).equals(terminator(no))) return;
        if (entry!=null) {sinkStores(yes);sinkStores(no);}
        int t=storeSuffix(yes), f=storeSuffix(no), count=Math.max(t,f);
        if (count==0 || count>3 || (t!=f && Math.min(t,f)>0)) return;
        if (entry!=null && t!=f && count==1
                && conditionalUpdate(entry,parent,t==1?yes:no,t==1?no:yes,condition,t==1)) return;
        String target=null;
        if (entry!=null && t==1 && f==1) {
            Matcher left=WRITE32.matcher(yes.lines.get(yes.lines.size()-2));
            Matcher right=WRITE32.matcher(no.lines.get(no.lines.size()-2));
            if (!left.matches() || !right.matches() || !left.group(2).equals(right.group(2))) return;
            target=left.group(2);
            if (coalesceReads(parent,yes,no,condition,target)) return;
        }
        int predicated=0;
        List<String> merged=new ArrayList<>();
        for (BasicBlock arm:List.of(yes,no)) {
            int n=arm.lines.size()-1-(arm==yes?t:f);
            if ((arm==yes?t:f)==0 && n>0 && (entry==null || n>3)) return;
            for (int i=0;i<n;i++) {
                String line=arm.lines.get(i);
                int eq=line.indexOf(" = ");
                if (eq<0) return;
                String rhs=line.substring(eq+3);
                Matcher read=READ32.matcher(line);
                if (target!=null && read.matches() && ++predicated==1) {
                    String ptr=read.group(2);
                    String selected=ir.emit(merged,"select i1 "+condition+", ptr "
                            +(arm==yes?ptr:target)+", ptr "+(arm==no?ptr:target));
                    merged.add(read.group(1)+" = load i32, ptr "+selected);
                    continue;
                }
                if (!safeArithmetic(rhs)) return;
                merged.add(line);
            }
        }
        Map<String,String> previousReads=t!=f && parent.predecessors.size()==1
                ?knownMemory(parent.predecessors.get(0),Map.of(),null):Map.of();
        Map<String,String> old=t==f?Map.of():knownMemory(parent,previousReads,null);
        for (int i=0;i<count;i++) {
            Matcher a=WRITE32.matcher(yes.lines.get(yes.lines.size()-1-t+(t==0?0:i)));
            Matcher b=WRITE32.matcher(no.lines.get(no.lines.size()-1-f+(f==0?0:i)));
            boolean left=a.matches(), right=b.matches();
            String ptr=left?a.group(2):b.group(2);
            if (left && right && !ptr.equals(b.group(2))) return;
            String previous=old.get(ptr);
            if (t!=f && (previous==null || previous.equals("undef"))) {
                if (entry==null || count!=1 || !ptr.startsWith("%")) return;
                if (scratch==null) {
                    scratch=ir.fresh();
                    discardSlots.add(scratch);
                    entry.lines.add(0,scratch+" = alloca i32");
                }
                String address=ir.emit(merged,"select i1 "+condition+", ptr "+(left?ptr:scratch)
                        +", ptr "+(right?ptr:scratch));
                merged.add("store i32 "+(left?a.group(1):b.group(1))+", ptr "+address);
                continue;
            }
            String select=ir.emit(merged,"select i1 "+condition+", i32 "+(left?a.group(1):previous)
                    +", i32 "+(right?b.group(1):previous));
            merged.add("store i32 "+select+", ptr "+ptr);
        }
        parent.lines.addAll(parent.lines.size()-1,merged);
        yes.lines.subList(0,yes.lines.size()-1).clear();
        no.lines.subList(0,no.lines.size()-1).clear();
    }

    private boolean flattenLogic(Map<String,BasicBlock> blocks, BasicBlock from, String cond,
                                 BasicBlock rhs, BasicBlock done, boolean and) {
        if (done.predecessors.size()!=2 || !done.lines.get(0).contains(" = phi i1 ")
                || !terminator(rhs).equals("br label %"+done.name) || !speculatable(rhs)) return false;
        List<String> merged=new ArrayList<>(rhs.lines.subList(0,rhs.lines.size()-1));
        for (String line:done.lines) {
            if (!line.contains(" = phi ")) {merged.add(line);continue;}
            String type=line.contains(" = phi i1 ")?"i1 ":line.contains(" = phi i32 ")?"i32 ":null;
            String left=edgeValue(line,and?rhs.name:from.name), right=edgeValue(line,and?from.name:rhs.name);
            if (type==null || left==null || right==null) return false;
            merged.add(line.substring(0,line.indexOf(" = "))+" = select i1 "+cond+", "+type+left+", "+type+right);
        }
        absorb(blocks,from,done,merged);
        blocks.remove(rhs.name);
        return true;
    }

    void collapseBranches(Map<String,BasicBlock> blocks,boolean finish) {
        scratch=null;
        ProvenRead witness=new ProvenRead(finish?blocks:null);
        boolean changed;
        do {
            changed = false;
            rebuildPredecessors(blocks);
            for (BasicBlock b : blocks.values()) {
                String branch = terminator(b);
                if (branch.startsWith("br label %")) {
                    BasicBlock child = blocks.get(branch.substring(10));
                    if (child != b && child.predecessors.size() == 1 && !child.lines.get(0).contains(" = phi ")) {
                        absorb(blocks, b, child, child.lines);
                        changed = true;
                        break;
                    }
                    continue;
                }
                Matcher cond = COND.matcher(branch);
                if (!cond.matches()) continue;
                BasicBlock yes = blocks.get(cond.group(2)), no = blocks.get(cond.group(3));
                if (yes!=no && yes!=b && no!=b) {
                    if (flattenLogic(blocks,b,cond.group(1),yes,no,true)
                            || flattenLogic(blocks,b,cond.group(1),no,yes,false)) {
                        changed=true;
                        break;
                    }
                    factorBranchPrefix(blocks,b,yes,no);
                    if (!finish || !mergeReadUpdate(blocks,b,yes,no,cond.group(1)))
                        mergeGuardedWrite(finish?blocks.get("entry"):null,b,yes,no,cond.group(1));
                }
                if (yes == no || yes == b || no == b
                        || yes.lines.size()+no.lines.size()>22) continue;
                if (Math.min(yes.lines.size(),no.lines.size())==1
                        && Math.max(yes.lines.size(),no.lines.size())>7) continue;
                String left = terminator(yes), right = terminator(no);
                List<String> merged=guardedArithmetic(yes,cond.group(1),true,finish,witness);
                if (merged==null) continue;
                List<String> other=guardedArithmetic(no,cond.group(1),false,finish,witness);
                if (other==null) continue;
                merged.addAll(other);
                String select = "select i1 " + cond.group(1) + ", i32 ";
                if (left.startsWith("ret i32 ") && right.startsWith("ret i32 ")) {
                    String result = ir.emit(merged, select+left.substring(8)+", i32 "+right.substring(8));
                    merged.add("ret i32 " + result);
                    b.lines.remove(b.lines.size()-1);
                    b.lines.addAll(merged);
                } else if (left.startsWith("br label %") && left.equals(right)) {
                    BasicBlock join = blocks.get(left.substring(10));
                    if (join == b || join.predecessors.size()!=2) continue;
                    boolean valid = true;
                    for (String line : join.lines) {
                        if (!line.contains(" = phi ")) { merged.add(line); continue; }
                        if (!line.contains(" = phi i32 ")) { valid=false; break; }
                        String a = edgeValue(line,yes.name), c = edgeValue(line,no.name);
                        if (a==null || c==null) { valid=false; break; }
                        merged.add(line.substring(0,line.indexOf(" = "))+ " = " +select+a+", i32 "+c);
                    }
                    if (!valid) continue;
                    absorb(blocks, b, join, merged);
                } else continue;
                blocks.remove(yes.name);
                blocks.remove(no.name);
                changed = true;
                break;
            }
        } while (changed);
    }

    private record Increment(String cond, boolean onTrue, boolean subtract, String step) {}

    private String groupedSteps(String dest,String rhs,Map<String,Set<String>> incoming,
                                Map<String,String> defs,List<String> out) {
        if (!rhs.startsWith("select i1 ") || incoming.values().stream().noneMatch(s->s.contains(dest))) return rhs;
        List<Increment> chain=new ArrayList<>();
        String current=rhs;
        while (true) {
            Matcher choice=CHOICE.matcher(current);
            if (!choice.matches()) return rhs;
            String base=null;
            for (int side=2;side<=3;side++) {
                Matcher op=BINARY.matcher(defs.getOrDefault(choice.group(side),""));
                String source=choice.group(5-side);
                if (!op.matches() || !(op.group(1).equals("add") || op.group(1).equals("sub"))) continue;
                String step=op.group(3);
                if (!op.group(2).equals(source)) {
                    if (!op.group(1).equals("add") || !op.group(3).equals(source)) continue;
                    step=op.group(2);
                }
                base=source;
                chain.add(new Increment(choice.group(1),side==2,op.group(1).equals("sub"),step));
                break;
            }
            if (base==null) return rhs;
            if (incoming.getOrDefault(base,Set.of()).contains(dest)) {
                if (chain.size()<2) return rhs;
                String delta="0";
                for (Increment incr:chain) {
                    String value=ir.emit(out,"select i1 "+incr.cond+", i32 "
                            +(incr.onTrue?incr.step:"0")+", i32 "+(incr.onTrue?"0":incr.step));
                    delta=ir.emit(out,(incr.subtract?"sub":"add")+" i32 "+delta+", "+value);
                }
                return "add i32 "+base+", "+delta;
            }
            current=defs.getOrDefault(base,"");
        }
    }

    void conditionalSteps(Collection<BasicBlock> blocks) {
        Map<String,Set<String>> incoming=new LinkedHashMap<>();
        for (BasicBlock b:blocks) for (String line:b.lines) {
            if (!line.contains(" = phi i32 ")) break;
            String name=line.substring(0,line.indexOf(" = "));
            Matcher edge=INCOMING.matcher(line);
            while (edge.find()) incoming.computeIfAbsent(name,k->new HashSet<>()).add(edge.group(1));
        }
        for (BasicBlock b:blocks) {
            Map<String,String> defs=new LinkedHashMap<>();
            List<String> out=new ArrayList<>();
            for (String line:b.lines) {
                int eq=line.indexOf(" = ");
                if (eq>=0) {
                    String dest=line.substring(0,eq), rhs=line.substring(eq+3);
                    rhs=groupedSteps(dest,rhs,incoming,defs,out);
                    line=dest+" = "+rhs;
                    Matcher choice=CHOICE.matcher(rhs);
                    if (choice.matches()) {
                        Matcher a=BINARY.matcher(defs.getOrDefault(choice.group(2),""));
                        Matcher c=BINARY.matcher(defs.getOrDefault(choice.group(3),""));
                        if (a.matches() && c.matches() && a.group(1).equals(c.group(1))) {
                            boolean update=(a.group(1).equals("add") || a.group(1).equals("sub"))
                                    && incoming.getOrDefault(a.group(2),Set.of()).contains(dest);
                            if (update && a.group(2).equals(c.group(2))) {
                                String delta=ir.emit(out,"select i1 "+choice.group(1)
                                        +", i32 "+a.group(3)+", i32 "+c.group(3));
                                rhs=a.group(1)+" i32 "+a.group(2)+", "+delta;
                            }
                            line=dest+" = "+rhs;
                            choice=CHOICE.matcher(rhs);
                        }
                    }
                    if (choice.matches()) {
                        for (int side=2;side<=3;side++) {
                            String update=choice.group(side), base=choice.group(5-side);
                            if (!incoming.getOrDefault(base,Set.of()).contains(dest)) continue;
                            Matcher op=BINARY.matcher(defs.getOrDefault(update,""));
                            if (!op.matches() || !(op.group(1).equals("add") || op.group(1).equals("sub"))) continue;
                            String step=op.group(3);
                            if (!op.group(2).equals(base)) {
                                if (!op.group(1).equals("add") || !step.equals(base)) continue;
                                step=op.group(2);
                            }
                            String delta=ir.emit(out,"select i1 "+choice.group(1)+", i32 "
                                    +(side==2?step:"0")+", i32 "+(side==3?step:"0"));
                            rhs=op.group(1)+" i32 "+base+", "+delta;
                            line=dest+" = "+rhs;
                            break;
                        }
                    }
                    defs.put(dest,rhs);
                }
                out.add(line);
            }
            b.lines=out;
        }
    }

    void padUpdates(Map<String,BasicBlock> blocks) {
        BasicBlock entry=blocks.get("entry");
        Map<String,Integer> total=new LinkedHashMap<>(), old=new LinkedHashMap<>();

        Set<String> moved=new HashSet<>();
        for (BasicBlock b:blocks.values()) {
            Map<String,String> local=new LinkedHashMap<>();
            List<String> output=new ArrayList<>();
            for (String s:b.lines) {
                int at=s.indexOf(" = getelementptr ");
                if (at>0) local.put(s.substring(0,at),s.substring(at+3));
                Matcher choose=POINTER_CHOICE.matcher(s);
                if (choose.matches()) {
                    boolean yes=initializedCells.contains(choose.group(4));
                    String cell=choose.group(yes?4:3);
                    Matcher gep=ARRAY_GEP.matcher(local.getOrDefault(choose.group(yes?3:4),""));
                    if (initializedCells.contains(cell) && !moved.contains(cell) && gep.matches()
                            && entry.lines.contains(gep.group(2)+" = alloca "+gep.group(1))) {
                        String base=gep.group(2);
                        Integer n=constant(gep.group(1).substring(1,gep.group(1).indexOf(' ')));
                        if (n!=null && n>0 && n<Integer.MAX_VALUE-512 && total.getOrDefault(base,n)-n<256) {
                            int slot=total.getOrDefault(base,n);

                            if (!padOnly.contains(cell)) { output.add(s); continue; }
                            total.put(base,slot+1);
                            String index=ir.emit(output,"select i1 "+choose.group(2)+", i32 "
                                    +(yes?gep.group(3):slot)+", i32 "+(yes?slot:gep.group(3)));

                            old.put(base,n);
                            moved.add(cell);
                            s=choose.group(1)+" = getelementptr "+gep.group(1)+", ptr "+base+", i32 0, i32 "+index;
                        }
                    }
                }
                output.add(s);
            }
            b.lines=output;
        }
        if (total.isEmpty()) return;
        for (var change:total.entrySet()) {
            String base=change.getKey();
            int n=old.get(base), m=change.getValue();
            String type="["+m+" x i32]";
            int at=entry.lines.indexOf(base+" = alloca ["+n+" x i32]");
            entry.lines.set(at,base+" = alloca "+type);
            for (int i=n;i<m;i++) {
                String cell=ir.fresh();
                entry.lines.add(++at,cell+" = getelementptr "+type+", ptr "+base+", i32 0, i32 "+i);
                entry.lines.add(++at,"store i32 0, ptr "+cell);
            }
        }
        for (BasicBlock b:blocks.values()) {
            b.lines.replaceAll(line->{
                int at=line.indexOf(" = getelementptr ");
                if (at<1) return line;
                Matcher gep=ARRAY_GEP.matcher(line.substring(at+3));
                if (!gep.matches() || !total.containsKey(gep.group(2))) return line;
                String base=gep.group(2);
                return line.replace("getelementptr ["+old.get(base)+" x i32]", "getelementptr ["+total.get(base)+" x i32]");
            });
        }
    }

    void colocateScratch(Map<String,BasicBlock> blocks) {
        BasicBlock entry=blocks.get("entry");
        Map<String,Integer> padding=new LinkedHashMap<>();
        for (BasicBlock block:blocks.values()) {
            Map<String,String> pointers=new LinkedHashMap<>();
            List<String> lines=new ArrayList<>();
            for (String line:block.lines) {
                int at=line.indexOf(" = getelementptr ");
                if (at>=0) pointers.put(line.substring(0,at),line.substring(at+3));
                Matcher pick=POINTER_CHOICE.matcher(line);
                if (pick.matches()) {
                    boolean left=discardSlots.contains(pick.group(4));
                    Matcher gep=ARRAY_GEP.matcher(pointers.getOrDefault(pick.group(left?3:4),""));
                    if (discardSlots.contains(pick.group(left?4:3)) && gep.matches()
                            && entry.lines.contains(gep.group(2)+" = alloca "+gep.group(1))) {
                        Integer n=constant(gep.group(1).substring(1,gep.group(1).indexOf(' ')));
                        if (n!=null && n>0 && n<Integer.MAX_VALUE && gep.group(1).equals("["+n+" x i32]")) {
                            padding.put(gep.group(2),n);
                            String index=ir.emit(lines,"select i1 "+pick.group(2)+", i32 "
                                    +(left?gep.group(3):n)+", i32 "+(left?n:gep.group(3)));
                            line=pick.group(1)+" = getelementptr ["+(n+1)+" x i32], ptr "+gep.group(2)
                                    +", i32 0, i32 "+index;
                        }
                    }
                }
                lines.add(line);
            }
            block.lines=lines;
        }
        for (var item:padding.entrySet()) {
            String base=item.getKey()+" = alloca [";
            int n=item.getValue();
            int i=entry.lines.indexOf(base+n+" x i32]");
            entry.lines.set(i,base+(n+1)+" x i32]");
        }
    }

}

final class ProvenRead {
    private static final Pattern ARRAY=Pattern.compile("(%\\w+) = alloca \\[(\\d+) x i32\\]");
    private static final Pattern AT=Pattern.compile("(%\\w+) = getelementptr \\[(\\d+) x i32\\], ptr (%\\w+), i32 0, i32 (%\\w+)");
    private record Address(String index,int size) {}
    private final Map<String,Integer> arrays=new HashMap<>();
    private static final Pattern USE=Pattern.compile("%[\\w.$]+");
    private final Map<String,BasicBlock> blocks;

    ProvenRead(Map<String,BasicBlock> blocks) {
        this.blocks=blocks;
        if (blocks==null) return;
        BasicBlock entry=blocks.get("entry");
        if (entry!=null) for (String line:entry.lines) {
            Matcher m=ARRAY.matcher(line);
            if (!m.matches()) continue;
            Integer size=constant(m.group(2));
            if (size!=null && size>0) arrays.put(m.group(1),size);
        }
    }

    private void collect(Map<String,Address> locations,String line) {
        Matcher m=AT.matcher(line);
        if (!m.matches()) return;
        Integer size=arrays.get(m.group(3));
        if (size!=null && size.equals(constant(m.group(2))))
            locations.put(m.group(1),new Address(m.group(4),size));
    }

    boolean slowFeedback(BasicBlock arm) {
        if (arm.predecessors.size()!=1 || !terminator(arm).startsWith("br label %")) return false;
        BasicBlock parent=arm.predecessors.get(0);
        if (parent.predecessors.size()!=1) return false;
        BasicBlock head=parent.predecessors.get(0);
        BasicBlock join=blocks.get(terminator(arm).substring(10));
        if (!terminator(join).equals("br label %"+head.name)) return false;
        Matcher branch=COND.matcher(terminator(parent));
        if (!branch.matches()) return false;
        BasicBlock other=blocks.get(branch.group(branch.group(2).equals(arm.name)?3:2));
        for (String line:other.lines) if (READ32.matcher(line).matches()) return false;
        String prefix=branch.group(1)+" = ";
        for (String line:parent.lines) {
            if (!line.startsWith(prefix)) continue;
            Matcher cmp=COMPARE.matcher(line.substring(prefix.length()));
            if (!cmp.matches()) return false;
            Set<String> next=new HashSet<>();
            for (String phi:head.lines) {
                int at=phi.indexOf(" = phi i32 ");
                if (at<0) break;
                String x=phi.substring(0,at);
                if (cmp.group(2).equals(x) || cmp.group(3).equals(x)) {
                    String target=edgeValue(phi,join.name);
                    if (target!=null) next.add(target);
                }
            }
            return !next.isEmpty() && feedsDivisions(arm,next);
        }
        return false;
    }

    boolean feedsDivisions(BasicBlock arm) {
        return feedsDivisions(arm,null);
    }

    private boolean feedsDivisions(BasicBlock arm,Set<String> targets) {
        String end=terminator(arm);
        if (!end.startsWith("br label %")) return false;
        BasicBlock join=blocks.get(end.substring(10));
        Map<String,Integer> depth=new HashMap<>();
        for (String line:join.lines) {
            int eq=line.indexOf(" = ");
            if (eq<0) continue;
            String rhs=line.substring(eq+3);
            int d=rhs.startsWith("phi i32 ")?0:-1;
            Matcher m=USE.matcher(rhs);
            while (m.find()) d=Math.max(d,depth.getOrDefault(m.group(),-1));
            if (d<0) continue;
            if (rhs.startsWith("srem ") || rhs.startsWith("sdiv ")) d++;
            if (d>=2 && (targets==null || targets.contains(line.substring(0,eq)))) return true;
            depth.put(line.substring(0,eq),d);
        }
        return false;
    }

    String substitute(BasicBlock arm,String ptr) {
        if (arm.lines.size()>5) return null;
        Map<String,String> base=new LinkedHashMap<>();
        String root=null;
        for (String line:arm.lines) {
            Matcher p=AT.matcher(line);
            if (p.matches() && p.group(1).equals(ptr)) root=p.group(3);
        }
        if (root==null) return null;
        for (String line:arm.predecessors.get(0).lines) {
            Matcher p=AT.matcher(line),r=READ32.matcher(line);
            if (p.matches()) base.put(p.group(1),p.group(3));
            if (r.matches() && root.equals(base.get(r.group(2)))) return r.group(2);
        }
        return null;
    }

    boolean permits(BasicBlock arm,String ptr) {
        if (arrays.isEmpty()) return false;
        Map<String,Address> locations=new HashMap<>();
        Map<String,Integer> sizes=new HashMap<>();
        for (String line:arm.predecessors.get(0).lines) {
            collect(locations,line);
            Matcher r=READ32.matcher(line),w=WRITE32.matcher(line);
            if (!r.matches() && !w.matches()) continue;
            Address addr=locations.get(r.matches()?r.group(2):w.group(2));
            if (addr!=null) sizes.merge(addr.index,addr.size,Math::min);
        }
        for (String line:arm.lines) collect(locations,line);
        Address target=locations.get(ptr);
        if (target==null || sizes.isEmpty()) return false;
        if (sizes.containsKey(target.index)) return sizes.get(target.index)<=target.size;
        Map<String,Span> ranges=new HashMap<>();
        sizes.forEach((x,n)->ranges.put(x,new Span(0,n-1)));
        for (String line:arm.lines) {
            int at=line.indexOf(" = ");
            if (at<0) continue;
            String rhs=line.substring(at+3);
            Matcher op=BINARY.matcher(rhs);
            if (!op.matches()) continue;
            String a=op.group(2),b=op.group(3);
            if ((!ranges.containsKey(a) && constant(a)==null) ||
                    (!ranges.containsKey(b) && constant(b)==null)) continue;
            Span range=Span.infer(ranges,rhs);
            if (range!=Span.FULL) ranges.put(line.substring(0,at),range);
        }
        Span result=ranges.get(target.index);
        return result!=null && result.lo()>=0 && result.hi()<target.size;
    }
}

final class ConditionalReads {
    private static final Pattern PHI=Pattern.compile("(%\\w+) = phi i1 .+");
    private static final Pattern SELECT=Pattern.compile("select i1 (true|false|%\\w+), (i32|ptr) (\\S+), \\2 (\\S+)");
    private static final Pattern INDEX=Pattern.compile("(getelementptr \\[\\d+ x i32\\], ptr [^,]+, i32 0, i32 )(%\\w+)");
    private static final Pattern ID=Pattern.compile("%\\w+");
    private final Optimizer gen;
    ConditionalReads(Optimizer gen) { this.gen=gen; }

    private record Edge(BasicBlock source,BasicBlock target,String flag) {}
    private boolean collect(BasicBlock join,List<Edge> paths,Set<BasicBlock> remove,Map<String,Integer> uses) {
        if (join.predecessors.size()!=2 || remove.size()>2) return false;
        for (BasicBlock p:join.predecessors) {
            String flag=edgeValue(join.lines.get(0),p.name);
            if (flag==null || remove.contains(p)) return false;
            if (!flag.startsWith("%")) {
                if (!(flag.equals("true") || flag.equals("false"))) return false;
            } else if (p.lines.size()==2 && p.lines.get(0).startsWith(flag+" = phi i1 ")
                    && terminator(p).equals("br label %"+join.name) && uses.getOrDefault(flag,0)==1) {
                remove.add(p);
                if (!collect(p,paths,remove,uses)) return false;
                continue;
            }
            paths.add(new Edge(p,join,flag));
        }
        return true;
    }

    private String type(String rhs) {
        if (rhs.startsWith("getelementptr ")) return "ptr";
        if (rhs.startsWith("load i32, ptr ") || rhs.startsWith("add i32 ") || rhs.startsWith("sub i32 ")) return "i32";
        if (rhs.startsWith("icmp ")) return "i1";
        Matcher pick=SELECT.matcher(rhs);
        return pick.matches()?pick.group(2):null;
    }

    private String cloneRhs(String rhs,List<String> lines,Map<String,String[]> choices) {
        Matcher pick=SELECT.matcher(rhs);
        if (pick.matches() && !pick.group(1).startsWith("%"))
            return pick.group(pick.group(1).equals("true")?3:4);
        Matcher gep=INDEX.matcher(rhs);
        if (gep.matches() && choices.containsKey(gep.group(2))) {
            String[] sel=choices.get(gep.group(2));
            String a=null,b=null;
            for (String line:lines) {
                if (line.endsWith(" = "+gep.group(1)+sel[1])) a=line.substring(0,line.indexOf(' '));
                if (line.endsWith(" = "+gep.group(1)+sel[2])) b=line.substring(0,line.indexOf(' '));
            }
            if (a!=null && b!=null) return "select i1 "+sel[0]+", ptr "+a+", ptr "+b;
        }
        return rhs;
    }

    boolean split(Map<String,BasicBlock> blocks,BasicBlock join) {
        if (join.lines.size()<4 || join.lines.size()>16 || join.predecessors.size()!=2) return false;
        Matcher head=PHI.matcher(join.lines.get(0));
        if (!head.matches()) return false;
        String flag=head.group(1);
        boolean read=false,select=false;
        Map<String,String> types=new LinkedHashMap<>();
        types.put(flag,"i1");
        List<String> body=join.lines.subList(1,join.lines.size()-1);
        for (String line:body) {
            if (line.startsWith("store i32 ")) continue;
            int eq=line.indexOf(" = ");
            if (eq<0) return false;
            String rhs=line.substring(eq+3), kind=type(rhs);
            if (kind==null) return false;
            select|=rhs.startsWith("select i1 "+flag+", ");
            read|=rhs.startsWith("load i32, ptr ");
            types.put(line.substring(0,eq),kind);
        }
        if (!select || !read) return false;
        Map<String,Integer> uses=new HashMap<>();
        for (BasicBlock b:blocks.values()) for (String line:b.lines) {
            int eq=line.indexOf(" = ");
            Matcher refs=ID.matcher(eq<0?line:line.substring(eq+3));
            while (refs.find()) uses.merge(refs.group(),1,Integer::sum);
        }
        List<Edge> paths=new ArrayList<>();
        Set<BasicBlock> remove=new LinkedHashSet<>(), sources=new HashSet<>();
        if (!collect(join,paths,remove,uses)) return false;
        int dynamic=0;
        for (Edge edge:paths) {
            BasicBlock p=edge.source;
            if (!sources.add(p) || p==join || remove.contains(p)) return false;
            if (edge.flag.startsWith("%")) {
                if (!terminator(p).equals("br label %"+edge.target.name)
                        || p.lines.stream().filter(s->s.contains(" = load i32, ptr ")).count()<2) return false;
                dynamic++;
            }
        }
        if (dynamic!=1) return false;
        Matcher branch=COND.matcher(terminator(join));
        String continuation=null;
        if (branch.matches() && !branch.group(2).equals(branch.group(3))) {
            for (int i=2;i<=3;i++) {
                BasicBlock dest=blocks.get(branch.group(i));
                if (dest.lines.size()==1 && terminator(dest).matches("ret i32 -?\\d+")) {
                    continuation=branch.group(5-i);
                    break;
                }
            }
        }
        Map<String,List<String>> incoming=new LinkedHashMap<>();
        for (String n:types.keySet()) incoming.put(n,new ArrayList<>());
        for (Edge edge:paths) {
            BasicBlock p=edge.source;
            if (terminator(p).equals("br label %"+edge.target.name)) p.lines.remove(p.lines.size()-1);
            else {
                BasicBlock trace=new BasicBlock("p6edge"+gen.fresh().substring(6));
                blocks.put(trace.name,trace);
                p.lines.set(p.lines.size()-1,renameValues(terminator(p),Map.of("%"+edge.target.name,"%"+trace.name)));
                p=trace;
            }
            Map<String,String> names=new LinkedHashMap<>();
            Map<String,String[]> choices=new HashMap<>();
            names.put(flag,edge.flag);
            for (String line:body) {
                int eq=line.indexOf(" = ");
                if (eq<0) { p.lines.add(renameValues(line,names)); continue; }
                String rhs=cloneRhs(renameValues(line.substring(eq+3),names),p.lines,choices);
                String n=rhs.contains(" ")?gen.emit(p.lines,rhs):rhs;
                names.put(line.substring(0,eq),n);
                Matcher pick=SELECT.matcher(rhs);
                if (pick.matches() && pick.group(2).equals("i32"))
                    choices.put(n,new String[]{pick.group(1),pick.group(3),pick.group(4)});
            }
            for (String n:types.keySet()) incoming.get(n).add("[ "+names.get(n)+", %"+p.name+" ]");
            if (continuation==null) p.lines.add("br label %"+join.name);
            else {
                names.put("%"+continuation,"%"+join.name);
                p.lines.add(renameValues(terminator(join),names));
            }
        }
        List<String> merged=new ArrayList<>();
        for (var item:types.entrySet()) merged.add(item.getKey()+" = phi "+item.getValue()+" "
                +String.join(", ",incoming.get(item.getKey())));
        merged.add(continuation==null?terminator(join):"br label %"+continuation);
        join.lines=merged;
        for (BasicBlock b:remove) blocks.remove(b.name);
        return true;
    }
}
