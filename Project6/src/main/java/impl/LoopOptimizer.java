package impl;

import java.util.*;
import java.util.regex.*;
import static impl.IR.*;

// Match a single backedge, try exact reductions, then unroll full groups with a scalar tail.
final class LoopOptimizer {
    private final Optimizer ir;
    LoopOptimizer(Optimizer ir) { this.ir = ir; }

    private boolean closeLinearLoop(Map<String,BasicBlock> blocks, Loop l) {
        Map<String,String> expressions = new LinkedHashMap<>();
        for (String line : l.instructions()) {
            int at = line.indexOf(" = ");
            if (at < 0 || !BINARY.matcher(line.substring(at+3)).matches()
                    || line.contains(" = sdiv ") || line.contains(" = srem ")) return false;
            expressions.put(line.substring(0,at),line.substring(at+3));
        }
        List<String> out = new ArrayList<>();
        String run = ir.emit(out, "icmp slt i32 " + l.start() + ", " + l.limit());
        out.add(l.index() + " = select i1 " + run + ", i32 " + l.limit() + ", i32 " + l.start());
        String n = ir.emit(out, "sub i32 " + l.index() + ", " + l.start());
        for (String name : l.initial().keySet()) {
            if (name.equals(l.index())) continue;
            Matcher update = BINARY.matcher(expressions.getOrDefault(l.next().get(name),""));
            if (!update.matches()) return false;
            String op = update.group(1), a = update.group(2), b = update.group(3);
            if (op.equals("add") && b.equals(name)) { b=a; a=name; }
            if (!a.equals(name) || !(op.equals("add") || op.equals("sub"))) return false;
            String delta;
            if (b.equals(l.index())) {
                String count = ir.emit(out,"zext i32 " + n + " to i64");
                String less = ir.emit(out,"sub i64 " + count + ", 1");
                String pair = ir.emit(out,"mul i64 " + count + ", " + less);
                String half = ir.emit(out,"lshr i64 " + pair + ", 1");
                String series = ir.emit(out,"trunc i64 " + half + " to i32");
                String base = ir.emit(out,"mul i32 " + n + ", " + l.start());
                delta = ir.emit(out,"add i32 " + series + ", " + base);
            } else {
                if (expressions.containsKey(b) || l.initial().containsKey(b) || b.equals("undef")) return false;
                delta = ir.emit(out,"mul i32 " + n + ", " + b);
            }
            out.add(name + " = " + op + " i32 " + l.initial().get(name) + ", " + delta);
        }
        out.add(l.head().lines.get(l.head().lines.size()-2));
        out.add("br label %" + successors(l.head()).get(1));
        l.head().lines = out;
        blocks.remove(l.body().name);
        return true;
    }

    private static final Pattern INDEXED = Pattern.compile("(%\\w+) = getelementptr \\[\\d+ x (.+)\\], ptr ([^,]+), i32 0, i32 (.+)");

    private Map<String,String> indexStrides(BasicBlock body, String index, Set<String> phis, Set<String> locals) {
        Map<String,String> strides=new LinkedHashMap<>();
        for (String line:body.lines) {
            Matcher gep=INDEXED.matcher(line);
            if (!gep.matches()) continue;
            String base=gep.group(3), subscript=gep.group(4);
            if (subscript.equals(index) && !locals.contains(base) && !phis.contains(base))
                strides.put(gep.group(1),gep.group(2));
            else if (strides.containsKey(base) && !locals.contains(subscript) && !phis.contains(subscript))
                strides.put(gep.group(1),strides.get(base));
        }
        return strides;
    }

    private record Stream(String base, String type) {}
    private record LaneAddress(Stream stream, long delta, boolean bounded) {}
    private Map<String,LaneAddress> laneAddresses(Loop l, int step, String predicate, Set<String> locals) {
        Map<String,LaneAddress> accesses=new LinkedHashMap<>();
        if (step==0) return accesses;
        long lo=Integer.MIN_VALUE, hi=Integer.MAX_VALUE;
        Integer first=constant(l.start()), end=constant(l.limit());
        if (step==1 && predicate.equals("slt")) {
            hi=(end==null ? hi : end)-1;
            if (first!=null) lo=first;
        } else if (step==-1 && predicate.equals("sgt")) {
            lo=(end==null ? lo : end)+1;
            if (first!=null) hi=first;
        } else if (step==1 && predicate.equals("sle") && end!=null && end<Integer.MAX_VALUE) {
            hi=end;
            if (first!=null) lo=first;
        } else if (step==-1 && predicate.equals("sge") && end!=null && end>Integer.MIN_VALUE) {
            lo=end;
            if (first!=null) hi=first;
        }
        Map<String,Long> indices=new LinkedHashMap<>();
        indices.put(l.index(),0L);
        for (String line:l.instructions()) {
            int eq=line.indexOf(" = ");
            if (eq<0) continue;
            Matcher m=BINARY.matcher(line.substring(eq+3));
            if (m.matches() && (m.group(1).equals("add") || m.group(1).equals("sub"))) {
                Long a=indices.get(m.group(2));
                Integer b=constant(m.group(3));
                if (a!=null && b!=null)
                    indices.put(line.substring(0,eq),m.group(1).equals("add") ? a+b : a-b);
            }
            Matcher g=INDEXED.matcher(line);
            if (!g.matches() || locals.contains(g.group(3)) || l.initial().containsKey(g.group(3))) continue;
            Long d=indices.get(g.group(4));
            if (d!=null)
                accesses.put(g.group(1),new LaneAddress(new Stream(g.group(3),g.group(2)),d,
                        lo+d>=Integer.MIN_VALUE && hi+d<=Integer.MAX_VALUE));
        }
        Set<Stream> direct=new HashSet<>();
        for (LaneAddress a:accesses.values()) if (a.delta==0) direct.add(a.stream);
        accesses.values().removeIf(a->!a.bounded && !direct.contains(a.stream));
        return accesses;
    }

    void normalizeLoopTests(Map<String,BasicBlock> blocks) {
        Map<String,String> inverse=Map.of("slt","sge","sgt","sle","sge","slt","sle","sgt");
        for (BasicBlock block:blocks.values()) {
            int last=block.lines.size()-1;
            Matcher branch=COND.matcher(terminator(block));
            if (last<1 || !branch.matches()) continue;
            BasicBlock back=blocks.get(branch.group(3));
            if (!terminator(back).equals("br label %"+block.name)) continue;
            String line=block.lines.get(last-1);
            if (!line.startsWith(branch.group(1)+" = icmp ")) continue;
            Matcher cmp=COMPARE.matcher(line.substring(line.indexOf(" = ")+3));
            if (!cmp.matches() || !inverse.containsKey(cmp.group(1))) continue;
            block.lines.remove(last);
            String test=ir.emit(block.lines,"icmp "+inverse.get(cmp.group(1))+" i32 "+cmp.group(2)+", "+cmp.group(3));
            block.lines.add("br i1 "+test+", label %"+back.name+", label %"+branch.group(2));
        }
    }

    void peelDivisorLoops(Map<String,BasicBlock> blocks) {
        rebuildPredecessors(blocks);
        int budget=96;
        for (BasicBlock head:new ArrayList<>(blocks.values())) {
            if (budget<12 || head.predecessors.size()!=2) continue;
            Matcher guard=COND.matcher(terminator(head));
            if (!guard.matches()) continue;
            BasicBlock body=blocks.get(guard.group(2)), done=blocks.get(guard.group(3));
            Matcher test=COND.matcher(terminator(body));
            if (body==head || body.predecessors.size()!=1 || !test.matches()) continue;
            BasicBlock a=blocks.get(test.group(2)), b=blocks.get(test.group(3));
            BasicBlock latch=head.predecessors.contains(a)?a:b, stop=latch==a?b:a;
            if (latch.lines.size()!=2 || latch.predecessors.size()!=1
                    || !terminator(latch).equals("br label %"+head.name)
                    || done.lines.size()!=1 || !terminator(done).startsWith("ret i32 ")
                    || stop.lines.size()!=1 || !terminator(stop).startsWith("ret i32 ")) continue;
            if (!head.predecessors.contains(latch)) continue;
            BasicBlock pre=head.predecessors.get(head.predecessors.get(0)==latch?1:0);
            if (!terminator(pre).equals("br label %"+head.name)) continue;
            String phi=head.lines.get(0);
            if (!phi.contains(" = phi i32 ")) continue;
            String index=phi.substring(0,phi.indexOf(" = "));
            String first=edgeValue(phi,pre.name), back=edgeValue(phi,latch.name);
            if (first==null || back==null || constant(first)==null) continue;
            String stepLine=latch.lines.get(0);
            if (!stepLine.startsWith(back+" = ")) continue;
            Matcher update=BINARY.matcher(stepLine.substring(stepLine.indexOf(" = ")+3));
            if (!update.matches() || !update.group(2).equals(index)) continue;
            Integer step=constant(update.group(3));
            if (step==null || step==0) continue;
            if (update.group(1).equals("sub")) step=-step;
            else if (!update.group(1).equals("add")) continue;
            List<String> before=head.lines.subList(1,head.lines.size()-1);
            List<String> inside=body.lines.subList(0,body.lines.size()-1);
            Set<String> local=new LinkedHashSet<>(List.of(index,back));
            boolean safe=true, useful=false;
            for (List<String> part:List.of(before,inside)) for (String line:part) {
                int eq=line.indexOf(" = ");
                if (eq<0 || !reusable(line.substring(eq+3))) { safe=false; break; }
                local.add(line.substring(0,eq));
                Matcher op=BINARY.matcher(line.substring(eq+3));
                if (op.matches() && (op.group(1).equals("srem") || op.group(1).equals("sdiv"))
                        && op.group(3).equals(index)) useful=true;
            }
            if (!safe || !useful || local.contains(terminator(done).substring(8))
                    || local.contains(terminator(stop).substring(8))) continue;
            int cost=before.size()+inside.size()+2, limit=Math.min(16,budget/cost);
            int value=constant(first);
            BasicBlock previous=pre;
            Map<String,BasicBlock> prefix=new LinkedHashMap<>();
            for (int n=0;n<limit && value!=0 && value!=-1;n++,value+=step) {
                BasicBlock check=new BasicBlock("p6check"+ir.nextOptimized++), run=new BasicBlock("p6try"+ir.nextOptimized++);
                prefix.put(check.name,check);
                prefix.put(run.name,run);
                Map<String,String> names=new LinkedHashMap<>();
                names.put(index,Integer.toString(value));
                names.put("%"+body.name,"%"+run.name);
                names.put("%"+latch.name,"%"+head.name);
                for (String dest:local) if (!dest.equals(index) && !dest.equals(back)) names.put(dest,ir.fresh());
                for (String line:before) check.lines.add(renameValues(line,names));
                check.lines.add(renameValues(terminator(head),names));
                for (String line:inside) run.lines.add(renameValues(line,names));
                run.lines.add(renameValues(terminator(body),names));
                previous.lines.set(previous.lines.size()-1,renameValues(terminator(previous),Map.of("%"+head.name,"%"+check.name)));
                previous=run;
                budget-=cost;
            }
            if (prefix.isEmpty()) continue;
            head.lines.set(0,index+" = phi i32 [ "+value+", %"+previous.name+" ], [ "+back+", %"+latch.name+" ]");
            if (inside.size()==2 && inside.get(1).startsWith(test.group(1)+" = "))
                ir.divisors.attach(prefix,previous,head,stop,index,value,step,local,before,inside,stop==a);
            Map<String,BasicBlock> ordered=new LinkedHashMap<>();
            for (BasicBlock block:blocks.values()) {
                if (block==head) ordered.putAll(prefix);
                ordered.put(block.name,block);
            }
            blocks.clear();
            blocks.putAll(ordered);
            rebuildPredecessors(blocks);
        }
    }

    private void forwardNeighbor(Map<String,BasicBlock> blocks,Loop l,String predicate,int step,
                                 Set<String> locals) {
        if (l.start().equals("undef") || l.limit().equals("undef")) return;
        record Access(String base,String type,int offset) {}
        Map<String,Integer> offsets=new LinkedHashMap<>();
        offsets.put(l.index(),0);
        Map<String,Access> ptrs=new LinkedHashMap<>();
        Map<Access,String> reads=new LinkedHashMap<>();
        record Write(String ptr,String value) {}
        List<Write> writes=new ArrayList<>();
        for (String line:l.instructions()) {
            Matcher w=WRITE32.matcher(line);
            if (w.matches()) {
                writes.add(new Write(w.group(2),w.group(1)));
                continue;
            }
            int at=line.indexOf(" = ");
            if (at<0 || line.contains(" = call ")) return;
            Matcher g=INDEXED.matcher(line),r=READ32.matcher(line),op=BINARY.matcher(line.substring(at+3));
            if (g.matches() && g.group(2).equals("i32") && !locals.contains(g.group(3))
                    && !l.initial().containsKey(g.group(3)) && offsets.containsKey(g.group(4))) {
                String type=line.substring(line.indexOf("getelementptr ")+14,line.indexOf(", ptr "));
                ptrs.put(g.group(1),new Access(g.group(3),type,offsets.get(g.group(4))));
            } else if (writes.isEmpty() && r.matches() && ptrs.containsKey(r.group(2))) {
                reads.putIfAbsent(ptrs.get(r.group(2)),r.group(1));
            } else if (op.matches() && (op.group(1).equals("add") || op.group(1).equals("sub"))) {
                Integer x=offsets.get(op.group(2)),y=constant(op.group(3));
                if (x!=null && y!=null)
                    offsets.put(line.substring(0,at),op.group(1).equals("sub")?x-y:x+y);
            }
        }
        String carried=null,stored=null;
        Access written=null;
        MemoryFlow flow=null;
        outer: for (int i=writes.size()-1;i>=0;i--) {
            Write w=writes.get(i);
            Access a=ptrs.get(w.ptr);
            if (a==null || w.value.equals("undef")) continue;
            String read=reads.get(new Access(a.base,a.type,a.offset-step));
            if (read==null) continue;
            for (int j=i+1;j<writes.size();j++) {
                if (flow==null) flow=new MemoryFlow(blocks.values());
                if (!flow.separate(flow.root(w.ptr),flow.root(writes.get(j).ptr))) continue outer;
            }
            carried=read;
            stored=w.value;
            written=a;
            break;
        }
        String previous=carried;
        if (previous==null) return;
        int delta=written.offset-step;
        List<String> pre=l.before().lines;
        String end=pre.remove(pre.size()-1);
        String pos=l.start();
        if (delta!=0) pos=ir.emit(pre,"add i32 "+pos+", "+delta);
        String ptr=ir.emit(pre,"getelementptr "+written.type+", ptr "+written.base+", i32 0, i32 "+pos);
        if (!l.body().name.equals(ir.flow.firstSuccessor(l.head(),l.before()))) {
            String safe=ir.fresh();
            List<String> entry=blocks.get("entry").lines;
            entry.add(0,"store i32 0, ptr "+safe);
            entry.add(0,safe+" = alloca i32");
            String take=ir.emit(pre,"icmp "+predicate+" i32 "+l.start()+", "+l.limit());
            ptr=ir.emit(pre,"select i1 "+take+", ptr "+ptr+", ptr "+safe);
        }
        String first=ir.emit(pre,"load i32, ptr "+ptr);
        pre.add(end);
        l.body().lines.removeIf(line->line.startsWith(previous+" = "));
        int i=l.initial().size();
        l.head().lines.add(i,previous+" = phi i32 [ "+first+", %"+l.before().name+" ], [ "+stored+", %"+l.body().name+" ]");
        l.initial().put(previous,first);
        l.next().put(previous,stored);
        locals.remove(previous);
        delayNeighbor(blocks,l,previous,locals);
    }

    private void delayNeighbor(Map<String,BasicBlock> blocks,Loop l,String previous,Set<String> locals) {
        Map<String,Integer> uses=new LinkedHashMap<>();
        for (BasicBlock b:blocks.values()) for (String line:b.lines) {
            int at=line.indexOf(" = ");
            Matcher m=REGISTER.matcher(at<0?line:line.substring(at+3));
            while (m.find()) uses.merge(m.group(),1,Integer::sum);
        }
        String state=previous;
        List<String> terms=new ArrayList<>();
        Set<String> removed=new LinkedHashSet<>();
        for (String line:l.instructions()) {
            int at=line.indexOf(" = ");
            if (at<0) continue;
            Matcher m=BINARY.matcher(line.substring(at+3));
            if (!m.matches() || !m.group(1).equals("add")) continue;
            String left=m.group(2),right=m.group(3);
            if (!state.equals(left) && !state.equals(right)) continue;
            if (!state.equals(previous)) removed.add(state);
            terms.add(state.equals(left)?right:left);
            state=line.substring(0,at);
            if (uses.getOrDefault(state,0)!=1) break;
        }
        if (terms.size()<2) return;
        List<String> out=new ArrayList<>();
        for (String line:l.body().lines) {
            int at=line.indexOf(" = ");
            String dest=at<0?"":line.substring(0,at);
            if (removed.contains(dest)) continue;
            if (dest.equals(state)) {
                String sum=terms.get(0);
                for (int i=1;i<terms.size();i++) {
                    sum=ir.emit(out,"add i32 "+sum+", "+terms.get(i));
                    locals.add(sum);
                }
                line=dest+" = add i32 "+sum+", "+previous;
            }
            out.add(line);
        }
        locals.removeAll(removed);
        l.body().lines=out;
    }

    private boolean shortRemainder(BasicBlock body) {
        if (body.lines.stream().noneMatch(s->s.contains(" = srem "))) return false;
        Map<String,Span> values=new LinkedHashMap<>(ir.privateLoads);
        for (String line:body.lines) {
            int at=line.indexOf(" = ");
            if (at<0) continue;
            String rhs=line.substring(at+3);
            Matcher rem=BINARY.matcher(rhs);
            if (rem.matches() && rem.group(1).equals("srem")) {
                Integer d=constant(rem.group(3));
                if (d!=null && d>1 && Span.get(values,rem.group(2)).magnitude()<2L*d) return true;
            }
            values.putIfAbsent(line.substring(0,at),Span.infer(values,rhs));
        }
        return false;
    }

    record OffsetLoad(String load,String op,String offset,boolean right) {
        Span at(Span range,Integer first) {
            if (range==null || first==null) return null;
            if (op.equals("add")) return Span.of(range.lo()+first,range.hi()+first);
            return right?Span.of(first-range.hi(),first-range.lo()):Span.of(range.lo()-first,range.hi()-first);
        }
    }
    OffsetLoad adjustedLoad(Loop l,Winner w) {
        if (l.instructions().size()!=7) return null;
        for (String line:l.instructions()) {
            if (!line.startsWith(w.candidate()+" = ")) continue;
            Matcher op=BINARY.matcher(line.substring(w.candidate().length()+3));
            if (!op.matches() || !(op.group(1).equals("add") || op.group(1).equals("sub"))) return null;
            for (int j=2;j<=3;j++) {
                String v=op.group(j),d=op.group(5-j);
                if (!d.equals(l.index()) && constant(d)==null) continue;
                for (String def:l.instructions()) {
                    Matcher r=READ32.matcher(def);
                    if (r.matches() && r.group(1).equals(v)) return new OffsetLoad(v,op.group(1),d,j==3);
                }
            }
        }
        return null;
    }

    private static Span fixedProgression(Integer start,Integer end,int step,boolean inclusive) {
        if (start==null || end==null || step==0) return null;
        long distance=step>0?(long)end-start:(long)start-end;
        if (inclusive) distance++;
        if (distance<=0) return null;
        long width=Math.abs((long)step);
        long count=1+(distance-1)/width;
        long after=start+count*step;
        if (after<Integer.MIN_VALUE || after>Integer.MAX_VALUE) return null;
        return new Span(Math.min(start,after),Math.max(start,after));
    }

    private static boolean smallShiftedRemainder(BasicBlock body,String index,Span range) {
        Map<String,Span> shifts=new LinkedHashMap<>();
        for (String line:body.lines) {
            int at=line.indexOf(" = ");
            if (at<0) continue;
            Matcher m=BINARY.matcher(line.substring(at+3));
            if (!m.matches()) continue;
            Integer k=constant(m.group(3));
            if (k==null) continue;
            String x=m.group(2);
            if (index.equals(x) && (m.group(1).equals("add") || m.group(1).equals("sub"))) {
                long offset=m.group(1).equals("sub")?-(long)k:k;
                shifts.put(line.substring(0,at),Span.of(range.lo()+offset,range.hi()+offset));
            } else if (m.group(1).equals("srem") && shifts.containsKey(x)
                    && shifts.get(x).magnitude()<2*Math.abs((long)k)) return true;
        }
        return false;
    }

    void transformLoops(Map<String, BasicBlock> blocks, Map<String,Span> bounds, boolean sink) {
        rebuildPredecessors(blocks);
        SmallLoops small=new SmallLoops(ir);
        WinnerReuse winners=new WinnerReuse(ir);
        List<BasicBlock> original = new ArrayList<>(blocks.values());
        for (int cursor=0;cursor<original.size();cursor++) {
            BasicBlock header=original.get(cursor);
            if (!blocks.containsKey(header.name) || header.predecessors.size() != 2) continue;
            Matcher branch = Pattern.compile("br i1 (%[A-Za-z0-9_]+), label %([^,]+), label %(.+)")
                    .matcher(header.lines.get(header.lines.size() - 1));
            if (!branch.matches()) continue;
            BasicBlock body = blocks.get(branch.group(2));
            if (body == header || body.predecessors.size() != 1 || !successors(body).equals(List.of(header.name))) continue;
            BasicBlock preheader = header.predecessors.get(0) == body ? header.predecessors.get(1) : header.predecessors.get(0);
            if (!header.predecessors.contains(body) || !successors(preheader).equals(List.of(header.name))) continue;
            if (body.lines.size() > 100) continue;
            Map<String, String> initial = new LinkedHashMap<>(), next = new LinkedHashMap<>();
            String comparison = null;
            boolean eligible = true;
            for (int i = 0; i < header.lines.size() - 1; i++) {
                String line = header.lines.get(i);
                if (line.contains(" = phi i32 ")) {
                    String name = line.substring(0, line.indexOf(" = "));
                    Matcher input = INCOMING.matcher(line);
                    while (input.find()) {
                        if (input.group(2).equals(preheader.name)) initial.put(name, input.group(1));
                        if (input.group(2).equals(body.name)) next.put(name, input.group(1));
                    }
                    if (!initial.containsKey(name) || !next.containsKey(name)) eligible = false;
                } else if (line.startsWith(branch.group(1) + " = icmp ")) comparison = line.substring(line.indexOf(" = ") + 3);
                else eligible = false;
            }
            if (!eligible || comparison == null) continue;
            Matcher condition = COMPARE.matcher(comparison);
            if (!condition.matches()) continue;
            String predicate = condition.group(1), induction = condition.group(2), limit = condition.group(3);
            if (initial.containsKey(limit)) continue;

            if (!initial.containsKey(induction)) continue;
            String update = null;
            Set<String> bodyDefinitions = new HashSet<>();
            for (String line : body.lines) {
                int equals = line.indexOf(" = ");
                if (equals >= 0) bodyDefinitions.add(line.substring(0, equals));
                if (line.startsWith(next.get(induction) + " = ")) update = line.substring(line.indexOf(" = ") + 3);
            }
            if (bodyDefinitions.contains(limit) || update == null) continue;
            Matcher addition = BINARY.matcher(update);
            if (!addition.matches() || !addition.group(2).equals(induction)) continue;
            String stride=addition.group(3);
            Integer increment=constant(stride);
            boolean dynamic=increment==null;
            boolean increasing=predicate.equals("slt") || predicate.equals("sle");
            boolean decreasing=predicate.equals("sgt") || predicate.equals("sge");
            if (!increasing && !decreasing) continue;
            int step=0;
            if (dynamic) {
                if (!stride.startsWith("%") || bodyDefinitions.contains(stride) || initial.containsKey(stride)
                        || !addition.group(1).equals("add") || body.lines.size()>16) continue;
            } else {
                if (addition.group(1).equals("sub")) step=-increment;
                else if (addition.group(1).equals("add")) step=increment;
                if ((increasing && step<=0) || (decreasing && step>=0)) continue;
            }
            Integer start=constant(initial.get(induction));
            if (sink) {
                if (!dynamic && start!=null && initial.size()==1
                        && new SparseResult(ir).apply(blocks,new Loop(preheader,header,body,initial,next,induction,limit),
                                blocks.get(branch.group(3)),step,predicate.endsWith("e"),bodyDefinitions))
                    rebuildPredecessors(blocks);
                else if (!dynamic && start!=null && initial.size()==1)
                    new RepeatCells(ir).apply(blocks,new Loop(preheader,header,body,initial,next,induction,limit),
                            blocks.get(branch.group(3)),step,predicate.endsWith("e"));
                continue;
            }
            if (!dynamic && start!=null && step!=0 && initial.size()==2
                    && new IncrementalFold(ir,new Loop(preheader,header,body,initial,next,induction,limit))
                    .expand(blocks,blocks.get(branch.group(3)),step,predicate.equals("sle") || predicate.equals("sge")))
                rebuildPredecessors(blocks);
            if (!dynamic && start!=null && constant(limit)!=null && initial.size()==3) {
                Loop scan=new Loop(preheader,header,body,initial,next,induction,limit);
                BasicBlock cold=winners.split(blocks,scan,blocks.get(branch.group(3)),step,predicate.endsWith("e"));
                if (cold!=null) {
                    original.add(cold);
                    rebuildPredecessors(blocks);
                    continue;
                }
            }
            if (!dynamic && start!=null && small.emit(blocks,
                    new Loop(preheader,header,body,initial,next,induction,limit),step,
                    predicate.equals("sle") || predicate.equals("sge"),branch.group(3),ir.privateLoads,bounds)) {
                rebuildPredecessors(blocks);
                continue;
            }
            boolean counted=step==1 && predicate.equals("slt") && start!=null && start>=0;
            Span progress=fixedProgression(start,constant(limit),step,predicate.equals("sle") || predicate.equals("sge"));
            if (progress!=null && !smallShiftedRemainder(body,induction,progress)) progress=null;
            if (progress==null && counted) progress=Span.COUNT;
            if (progress!=null) bounds.put(induction,progress);

            if ((step==1 && increasing) || (step==-1 && decreasing)) {
                Loop loop = new Loop(preheader, header, body, initial, next, induction, limit);
                boolean inclusive=predicate.equals("sle") || predicate.equals("sge");
                if ((step==1 && !inclusive && closeLinearLoop(blocks, loop)) || ir.vectors.vectorize(blocks,loop,inclusive,step<0)
                        || ir.vectors.vectorizeChain(blocks,loop,inclusive,step<0)
                        || (step==1 && !inclusive && new CyclicAccess(ir).split(blocks,loop))) {
                    rebuildPredecessors(blocks);
                    continue;
                }
                Integer trips=constant(limit);
                if (step==1 && !inclusive && start!=null && start==0 && trips!=null)
                    MemoryFlow.appendStore(blocks,loop,ir.branches.discardSlots,trips);
                forwardNeighbor(blocks,loop,predicate,step,bodyDefinitions);
            }
            BasicBlock fastHeader = new BasicBlock("p6u" + ir.nextOptimized++);
            BasicBlock fastBody = new BasicBlock("p6u" + ir.nextOptimized++);
            Map<String, String> fastNames = new LinkedHashMap<>();
            for (String name : initial.keySet()) {
                String group=ir.fresh();
                fastNames.put(name,group);
                Span range=ir.privateLoads.get(name);
                if (range!=null && shortRemainder(body)) bounds.put(group,range.union(new Span(0,0)));
            }
            Map<String, String> state = new LinkedHashMap<>(fastNames);
            Map<String,String> strides = indexStrides(body,induction,initial.keySet(),bodyDefinitions);
            Map<String,LaneAddress> streams=laneAddresses(new Loop(preheader,header,body,initial,next,induction,limit),
                    step,predicate,bodyDefinitions);
            Map<Stream,Map<Long,String>> lanes=new LinkedHashMap<>();
            Map<String,String> bases = new LinkedHashMap<>();
            // Larger groups need more live temporaries. Reserve them for cheap, strided loops.
            int factor = 4;
            if (!strides.isEmpty() && body.lines.size()<=16) {
                boolean costly = body.lines.stream().anyMatch(line -> line.contains(" = srem ")
                        || line.contains(" = sdiv ") || line.contains(" = call "));
                factor = costly ? 8 : 16;
            }
            List<String> setup=new ArrayList<>();
            String[] offsets=new String[factor];
            String groupStep=null;
            if (dynamic) {
                if (strides.isEmpty()) continue;
                offsets[1]=ir.emit(setup,"sext i32 "+stride+" to i64");
                for (int k=2;k<factor;k++)
                    offsets[k]=ir.emit(setup,"mul i64 "+offsets[1]+", "+k);
                groupStep=ir.emit(setup,"mul i32 "+stride+", "+factor);
            }
            for (int iteration = 0; iteration < factor; iteration++) {
                if (progress!=null) bounds.put(state.get(induction),progress);
                Map<String, String> names = new LinkedHashMap<>(state);
                names.put(branch.group(1), "true");
                for (String line : body.lines) {
                    int equals = line.indexOf(" = ");
                    if (equals >= 0) names.put(line.substring(0, equals), ir.fresh());
                }
                for (int i = 0; i < body.lines.size() - 1; i++) {
                    String line = body.lines.get(i);
                    int end = line.indexOf(" = ");
                    String dest = end<0 ? "" : line.substring(0,end);
                    if (iteration!=0 && (!dynamic || iteration==factor-1) && dest.equals(next.get(induction))) {
                        String change=dynamic?groupStep:Integer.toString((iteration+1)*step);
                        fastBody.lines.add(names.get(dest)+" = add i32 "+fastNames.get(induction)+", "+change);
                        continue;
                    }
                    LaneAddress access=streams.get(dest);
                    if (access!=null && !access.bounded) {
                        long offset=access.delta+(long)iteration*step, last=(long)(factor-1)*step;
                        if (offset<Math.min(last,0) || offset>Math.max(last,0)) access=null;
                    }
                    if (access!=null) {
                        long offset=access.delta+(long)iteration*step;
                        Map<Long,String> group=lanes.computeIfAbsent(access.stream,k->new LinkedHashMap<>());
                        if (group.containsKey(offset)) {
                            names.put(dest,group.get(offset));
                            continue;
                        }
                        if (!group.isEmpty()) {
                            Map.Entry<Long,String> origin=group.entrySet().iterator().next();
                            fastBody.lines.add(names.get(dest)+" = getelementptr "+access.stream.type+", ptr "
                                    +origin.getValue()+", i64 "+(offset-origin.getKey()));
                            group.put(offset,names.get(dest));
                            continue;
                        }
                        group.put(offset,names.get(dest));
                    } else if (strides.containsKey(dest)) {
                        if (iteration==0) bases.put(dest,names.get(dest));
                        else {
                            fastBody.lines.add(names.get(dest)+" = getelementptr "+strides.get(dest)+", ptr "
                                    +bases.get(dest)+", i64 "+(dynamic?offsets[iteration]:Long.toString((long)iteration*step)));
                            continue;
                        }
                    }
                    if (ir.privateLoads.containsKey(dest)) bounds.put(names.get(dest),ir.privateLoads.get(dest));
                    fastBody.lines.add(renameValues(line, names));
                }
                state = new LinkedHashMap<>();
                for (String name : initial.keySet()) state.put(name, renameValues(next.get(name), names));
            }
            fastBody.lines.add("br label %" + fastHeader.name);
            for (String name : initial.keySet()) fastHeader.lines.add(fastNames.get(name) + " = phi i32 [ "
                    + initial.get(name) + ", %" + preheader.name + " ], [ " + state.get(name) + ", %" + fastBody.name + " ]");
            String wideIndex = ir.emit(fastHeader.lines, "sext i32 " + fastNames.get(induction) + " to i64");
            String distance=Long.toString((long)(factor-1)*step), direction=null;
            if (dynamic) {
                distance=offsets[factor-1];
                direction=ir.emit(setup,"icmp "+(increasing?"sgt":"slt")+" i32 "+stride+", 0");
                preheader.lines.addAll(preheader.lines.size()-1,setup);
            }
            String finalIndex = ir.emit(fastHeader.lines, "add i64 " + wideIndex + ", " + distance);
            String wideLimit = ir.emit(fastHeader.lines, "sext i32 " + limit + " to i64");
            String guard = ir.emit(fastHeader.lines, "icmp " + predicate + " i64 " + finalIndex + ", " + wideLimit);
            if (dynamic) guard=ir.emit(fastHeader.lines,"and i1 "+direction+", "+guard);
            fastHeader.lines.add("br i1 " + guard + ", label %" + fastBody.name + ", label %" + header.name);
            preheader.lines.set(preheader.lines.size() - 1, "br label %" + fastHeader.name);
            ir.math.lowerInvariantDivision(preheader,fastHeader,fastBody);
            for (int i = 0; i < header.lines.size(); i++) {
                String line = header.lines.get(i);
                if (!line.contains(" = phi i32 ")) continue;
                String name = line.substring(0, line.indexOf(" = "));
                header.lines.set(i, name + " = phi i32 [ " + fastNames.get(name) + ", %" + fastHeader.name
                        + " ], [ " + next.get(name) + ", %" + body.name + " ]");
            }
            Map<String, BasicBlock> ordered = new LinkedHashMap<>();
            for (BasicBlock block : blocks.values()) {
                if (block == header) {
                    ordered.put(fastHeader.name, fastHeader);
                    ordered.put(fastBody.name, fastBody);
                }
                ordered.put(block.name, block);
            }
            blocks.clear();
            blocks.putAll(ordered);
            if (step == 1 && predicate.equals("slt")) {
                Loop l=new Loop(preheader,header,body,initial,next,induction,limit);
                if (new PhaseBatch(ir,l).emit(blocks,fastHeader)) {
                    rebuildPredecessors(blocks);
                    continue;
                }
                if (!new CycleReduction(ir).run(blocks,l,fastHeader)
                        && !ir.recurrences.deferRemainder(blocks,l,fastHeader,fastBody,factor,fastNames,false,false))
                    ir.recurrences.combineModularSteps(blocks,l,fastHeader,fastNames,bounds);
                Map<String,Span> retry=ir.ranges.specializeRanges(l,fastHeader,fastBody,fastNames,bounds,null);
                new OrbitReduction(ir).run(blocks,l,fastHeader);
                PeriodicMap.tryFold(ir,blocks,l);
                ir.ranges.retryRanges(blocks,l,fastHeader,fastNames,retry,factor);
            } else if (step==-1 && decreasing) {
                Loop l=new Loop(preheader,header,body,initial,next,induction,limit);
                if (!ir.recurrences.deferRemainder(blocks,l,fastHeader,fastBody,factor,fastNames,true,predicate.equals("sge"))
                        && predicate.equals("sgt")) ir.recurrences.reverseModulo(blocks,l,fastHeader);
            }
            if (!dynamic && !(step==1 && predicate.equals("slt"))) {
                Integer b=constant(limit);
                Span iv=Span.FULL;
                if (b!=null) {
                    long lo=increasing?Integer.MIN_VALUE:(long)b+(predicate.equals("sgt")?1:0);
                    long hi=decreasing?Integer.MAX_VALUE:(long)b-(predicate.equals("slt")?1:0);
                    if (lo<=hi) iv=new Span(lo,hi);
                }
                Loop l=new Loop(preheader,header,body,initial,next,induction,limit);
                ir.ranges.specializeRanges(l,fastHeader,fastBody,fastNames,bounds,iv);
            }
            rebuildPredecessors(blocks);
        }
    }

}

final class SmallLoops {
    private final Optimizer ir;
    private int budget=260;
    SmallLoops(Optimizer ir) { this.ir=ir; }

    private record Pair(String value,String position) {}

    private Pair choose(List<String> code,List<Pair> items,int lo,int hi,String predicate) {
        if (hi-lo==1) return items.get(lo);
        int mid=(lo+hi)/2;
        Pair a=choose(code,items,lo,mid,predicate), b=choose(code,items,mid,hi,predicate);
        String test=ir.emit(code,"icmp "+predicate+" i32 "+b.value+", "+a.value);
        String select="select i1 "+test+", i32 ";
        return new Pair(ir.emit(code,select+b.value+", i32 "+a.value),
                        ir.emit(code,select+b.position+", i32 "+a.position));
    }

    boolean emit(Map<String,BasicBlock> blocks,Loop l,int step,boolean inclusive,String exit,
                 Map<String,Span> loads,Map<String,Span> bounds) {
        Integer start=constant(l.start()),limit=constant(l.limit());
        if (start==null || limit==null || step==0 || l.initial().containsValue("undef")
                || l.next().containsValue("undef") || !terminator(l.body()).equals("br label %"+l.head().name)) return false;
        long distance=(step>0?(long)limit-start:(long)start-limit)+(inclusive?1:0);
        long stride=Math.abs((long)step);
        if (distance<=0 || distance>16*stride) return false;
        int n=(int)((distance+stride-1)/stride);
        long last=start+(long)n*step;
        if (last<Integer.MIN_VALUE || last>Integer.MAX_VALUE) return false;
        int cost=l.instructions().size()*n;
        if (cost>Math.min(144,budget)) return false;
        Winner w=n>=2?ir.vectors.indexedExtremum(l,step<0):null;
        if (w!=null && n<4 && (Math.abs(step)!=1 || !ir.vectors.firstWins(l,w))) w=null;
        if (w==null && n>12) return false;
        int divisions=0;
        for (String line:l.instructions())
            if (line.contains(" = phi ") || line.contains(" = alloca ") || line.contains("undef")
                    || line.contains("poison") || line.endsWith(":")) return false;
            else if (line.contains(" = srem ") || line.contains(" = sdiv ")) divisions++;
        if (divisions>=2 && n>=2) return false;
        if (divisions==1 && n>=4 && ir.recurrences.shortReduction(blocks,l,n,step,exit,loads,bounds)) {
            budget-=cost;
            return true;
        }
        Map<String,String> state=new LinkedHashMap<>(l.initial());
        List<String> code=new ArrayList<>();
        List<Pair> items=new ArrayList<>();
        boolean displaced=w!=null && ir.vectors.firstWins(l,w);
        if (w!=null && !displaced) items.add(new Pair(state.get(w.value()),state.get(w.position())));
        for (int i=0;i<n;i++) {
            Map<String,String> names=new HashMap<>(state);
            names.put(l.condition(),"true");
            for (String line:l.instructions()) {
                int eq=line.indexOf(" = ");
                if (eq<0) code.add(renameValues(line,names));
                else {
                    String rhs=renameValues(line.substring(eq+3),names);
                    String old=line.substring(0,eq),fresh=ir.emit(code,rhs);
                    names.put(old,fresh);
                    if (loads.containsKey(old)) bounds.put(fresh,loads.get(old));
                }
            }
            if (w!=null) items.add(new Pair(names.getOrDefault(w.candidate(),w.candidate()),state.get(l.index())));
            l.next().forEach((k,v)->state.put(k,names.getOrDefault(v,v)));
            state.put(l.index(),Long.toString(start+(long)(i+1)*step));
        }
        if (w!=null) {
            String pred=w.last()?w.predicate().substring(0,2)+"e":w.predicate();
            Pair best=choose(code,items,0,items.size(),pred);
            state.put(w.value(),best.value());
            state.put(w.position(),best.position());
            ir.vectors.forwardWinner(l,w,blocks.get(exit),displaced);
        }
        state.forEach((k,v)->code.add(k+" = add i32 "+v+", 0"));
        code.add(l.head().lines.get(l.head().lines.size()-2));
        code.add("br label %"+exit);
        budget-=cost;
        blocks.remove(l.body().name);
        l.head().lines=code;
        return true;
    }
}

final class CyclicAccess {
    private final Optimizer ir;
    private static final Pattern INDEX=Pattern.compile("getelementptr \\[\\d+ x i32\\], ptr \\S+, i32 0, i32 (\\S+)");
    private record Phase(String offset,int divisor) {}

    CyclicAccess(Optimizer ir) { this.ir=ir; }

    boolean split(Map<String,BasicBlock> blocks,Loop l) {
        if (!l.start().equals("0") || l.initial().size()>3 || l.instructions().size()>34) return false;
        Integer end=constant(l.limit());
        if (end!=null && end<32) return false;
        Set<String> local=new HashSet<>(l.initial().keySet());
        local.add(l.condition());
        Map<String,String> additions=new LinkedHashMap<>();
        Map<String,Phase> residues=new LinkedHashMap<>();
        Set<Phase> streams=new LinkedHashSet<>();
        additions.put(l.index(),"0");
        boolean write=false;
        for (String s:l.instructions()) {
            if (s.startsWith("store ")) { write=true; continue; }
            int eq=s.indexOf(" = ");
            if (eq<0 || s.contains(" = call ")) return false;
            String name=s.substring(0,eq),rhs=s.substring(eq+3);
            local.add(name);
            Matcher bin=BINARY.matcher(rhs), index=INDEX.matcher(rhs);
            if (bin.matches()) {
                String a=bin.group(2),b=bin.group(3);
                if (bin.group(1).equals("add")) {
                    if (b.equals(l.index())) { String tmp=a; a=b; b=tmp; }
                    if (a.equals(l.index()) && !local.contains(b) && (b.startsWith("%") || constant(b)!=null))
                        additions.put(name,b);
                } else if (bin.group(1).equals("srem") && additions.containsKey(a)) {
                    Integer d=constant(b);
                    if (d!=null && d>=32) residues.put(name,new Phase(additions.get(a),d));
                }
            } else if (index.matches() && residues.containsKey(index.group(1)))
                streams.add(residues.get(index.group(1)));
        }
        if (streams.isEmpty() || streams.size()>2 ||
                (!write && streams.stream().noneMatch(p->p.offset.startsWith("%")))) return false;
        List<String> guard=new ArrayList<>();
        String ok=ir.emit(guard,"icmp sge i32 "+l.limit()+", 32");
        for (Phase p:streams) if (!p.offset.equals("0")) {
            Integer k=constant(p.offset);
            if (k!=null && k<0) return false;
            String room=ir.emit(guard,"sub i32 -2147483648, "+l.limit());
            String fits=ir.emit(guard,"icmp ule i32 "+p.offset+", "+room);
            ok=ir.emit(guard,"and i1 "+ok+", "+fits);
        }
        String id=ir.fresh().substring(6);
        BasicBlock start=new BasicBlock("p6run"+id), head=new BasicBlock("p6span"+id),
                body=new BasicBlock("p6linear"+id), done=new BasicBlock("p6wrap"+id);
        Map<String,String> names=new LinkedHashMap<>(), init=new LinkedHashMap<>(), next=new LinkedHashMap<>();
        names.put(l.condition(),"true");
        for (String key:l.initial().keySet()) {
            String entry=ir.fresh(), inner=ir.fresh();
            names.put(key,inner);
            init.put(inner,entry);
            start.lines.add(entry+" = phi i32 [ "+l.initial().get(key)+", %"+l.before().name+" ], [ "+inner+", %"+done.name+" ]");
        }
        String iv=names.get(l.index()), base=init.get(iv);
        String len=ir.emit(start.lines,"sub i32 "+l.limit()+", "+base);
        Map<Phase,String> displacement=new LinkedHashMap<>();
        for (Phase p:streams) {
            String first=ir.emit(start.lines,"add i32 "+base+", "+p.offset);
            String phase=ir.emit(start.lines,"srem i32 "+first+", "+p.divisor);
            String left=ir.emit(start.lines,"sub i32 "+p.divisor+", "+phase);
            String shorter=ir.emit(start.lines,"icmp slt i32 "+left+", "+len);
            len=ir.emit(start.lines,"select i1 "+shorter+", i32 "+left+", i32 "+len);
            displacement.put(p,ir.emit(start.lines,"sub i32 "+phase+", "+base));
        }
        String stop=ir.emit(start.lines,"add i32 "+base+", "+len);
        start.lines.add("br label %"+head.name);
        for (String s:l.instructions()) {
            int at=s.indexOf(" = ");
            if (at>=0) {
                String name=s.substring(0,at);
                names.put(name,ir.fresh());
                String shift=displacement.get(residues.get(name));
                if (shift!=null) {
                    body.lines.add(names.get(name)+" = add i32 "+iv+", "+shift);
                    continue;
                }
            }
            body.lines.add(renameValues(s,names));
        }
        body.lines.add("br label %"+head.name);
        for (String key:l.initial().keySet()) {
            String inner=names.get(key), value=renameValues(l.next().get(key),names);
            next.put(inner,value);
            head.lines.add(inner+" = phi i32 [ "+init.get(inner)+", %"+start.name+" ], [ "+value+", %"+body.name+" ]");
        }
        String test=ir.emit(head.lines,"icmp slt i32 "+iv+", "+stop);
        head.lines.add("br i1 "+test+", label %"+body.name+", label %"+done.name);
        String again=ir.emit(done.lines,"icmp slt i32 "+iv+", "+l.limit());
        done.lines.add("br i1 "+again+", label %"+start.name+", label %"+l.head().name);
        Loop inner=new Loop(start,head,body,init,next,iv,stop);
        if (!ir.vectors.vectorize(blocks,inner,false,false)) return false;
        guard.add("br i1 "+ok+", label %"+start.name+", label %"+l.head().name);
        l.before().lines.remove(l.before().lines.size()-1);
        l.before().lines.addAll(guard);
        int pos=0;
        for (String key:l.initial().keySet()) {
            l.head().lines.set(pos,l.head().lines.get(pos)+", [ "+names.get(key)+", %"+done.name+" ]");
            pos++;
        }
        for (BasicBlock b:List.of(start,head,body,done)) blocks.put(b.name,b);
        return true;
    }
}

final class RepeatCells {
    private final Optimizer ir;
    private static final Pattern STORE=Pattern.compile("store i32 ([^,]+), ptr (%\\w+)");
    private static final Pattern LOAD=Pattern.compile("load i32, ptr (%\\w+)");
    RepeatCells(Optimizer ir) { this.ir=ir; }
    private String op(List<String> dst,String rhs) { return ir.emit(dst,rhs); }

    private String factor(List<String> dst,String visits,int a) {
        if (a==1) return visits;
        if (a==-1) return op(dst,"and i32 "+visits+", 1");
        String sum="0";
        int power=a,unit=1;
        for (int bit=0;bit<31;bit++) {
            if (power==1 && unit==0) break;
            String candidate=power==1?sum:op(dst,"mul i32 "+sum+", "+power);
            if (unit!=0) candidate=op(dst,"add i32 "+candidate+", "+unit);
            String mask=op(dst,"and i32 "+visits+", "+(1<<bit));
            String some=op(dst,"icmp ne i32 "+mask+", 0");
            sum=op(dst,"select i1 "+some+", i32 "+candidate+", i32 "+sum);
            unit*=power+1;
            power*=power;
        }
        return sum;
    }

    private static boolean uses(String line,String name) {
        Matcher m=REGISTER.matcher(line);
        while (m.find()) if (m.group().equals(name)) return true;
        return false;
    }

    boolean apply(Map<String,BasicBlock> blocks,Loop loop,BasicBlock tail,int step,boolean inclusive) {
        BasicBlock entry=loop.before(),inner=loop.head(),body=loop.body();
        if (entry.predecessors.size()!=1 || entry.lines.size()!=1 || tail.predecessors.size()!=1
                || tail.lines.size()!=2 || inner.lines.size()!=3 || body.lines.size()>40) return false;
        BasicBlock top=entry.predecessors.get(0);
        if (top.lines.size()!=3 || top.predecessors.size()!=2 || !top.predecessors.contains(tail)
                || !terminator(tail).equals("br label %"+top.name)) return false;
        Matcher branch=COND.matcher(terminator(top));
        if (!branch.matches() || !branch.group(2).equals(entry.name)) return false;
        BasicBlock out=blocks.get(branch.group(3));
        if (new HashSet<>(List.of(entry,inner,body,tail,top,out)).size()!=6) return false;
        BasicBlock pre=top.predecessors.get(0)==tail?top.predecessors.get(1):top.predecessors.get(0);
        String phi=top.lines.get(0);
        int split=phi.indexOf(" = phi i32 ");
        if (split<1 || !"0".equals(edgeValue(phi,pre.name))) return false;
        String cursor=phi.substring(0,split);
        String inc=edgeValue(phi,tail.name);
        String test=branch.group(1)+" = icmp slt i32 "+cursor+", ";
        if (!top.lines.get(1).startsWith(test) ||
                !tail.lines.get(0).equals(inc+" = add i32 "+cursor+", 1")) return false;
        String visits=top.lines.get(1).substring(test.length());
        if (visits.equals(cursor) || visits.equals("undef") || visits.equals("poison")) return false;
        Integer count=constant(visits),start=constant(loop.start()),limit=constant(loop.limit());
        if (count!=null && count<2 || start==null || limit==null || (step!=1 && step!=-1)) return false;
        long end=(long)limit+(inclusive?step:0);
        if (end>Integer.MAX_VALUE || end<Integer.MIN_VALUE || (end-start)*step<4) return false;
        Map<String,String> roots=new HashMap<>(),points=new HashMap<>();
        String dest=null,value=null;
        int position=-1;
        List<String> lines=loop.instructions();
        for (int i=0;i<lines.size();i++) {
            String line=lines.get(i);
            if (line.contains("undef") || line.contains("poison") || uses(line,cursor)) return false;
            int cut=line.indexOf(" = ");
            if (cut<0) {
                Matcher m=STORE.matcher(line);
                if (dest!=null || !m.matches()) return false;
                value=m.group(1);
                dest=m.group(2);
                position=i;
            } else {
                Matcher g=ARRAY_GEP.matcher(line.substring(cut+3));
                if (!g.matches()) continue;
                String name=line.substring(0,cut);
                if (!blocks.get("entry").lines.contains(g.group(2)+" = alloca "+g.group(1))) return false;
                roots.put(name,g.group(2));
                points.put(name,g.group(3));
            }
        }
        if (dest==null || !loop.index().equals(points.get(dest))) return false;
        String old=null;
        Map<String,Integer> coeff=new HashMap<>();
        for (int i=0;i<lines.size();i++) {
            if (i==position) continue;
            String line=lines.get(i);
            int cut=line.indexOf(" = ");
            String name=line.substring(0,cut),rhs=line.substring(cut+3);
            Matcher load=LOAD.matcher(rhs),bin=BINARY.matcher(rhs);
            if (load.matches()) {
                String p=load.group(1);
                if (!roots.containsKey(p) || i>position) return false;
                if (roots.get(p).equals(roots.get(dest))) {
                    if (old!=null || !loop.index().equals(points.get(p))) return false;
                    old=name;
                    coeff.put(name,1);
                }
            } else if (roots.containsKey(name)) {
                if (coeff.containsKey(points.get(name))) return false;
            } else if (bin.matches()) {
                String l=bin.group(2),r=bin.group(3);
                int x=coeff.getOrDefault(l,0),y=coeff.getOrDefault(r,0);
                if (x==0 && y==0) continue;
                int a;
                switch (bin.group(1)) {
                    case "add" -> a=x+y;
                    case "sub" -> a=x-y;
                    case "mul" -> {
                        Integer k=constant(x==0?l:r);
                        if (k==null) return false;
                        a=k*(x+y);
                    }
                    case "shl" -> {
                        Integer k=constant(r);
                        if (k==null || k<0 || k>=32) return false;
                        a=x<<k;
                    }
                    default -> { return false; }
                }
                if (a!=0) coeff.put(name,a);
            } else return false;
        }
        int a=coeff.getOrDefault(value,0);
        if (a!=0) {
            if (old==null) return false;
            List<String> setup=new ArrayList<>();
            String scale=factor(setup,visits,a);
            entry.lines.addAll(0,setup);
            List<String> work=new ArrayList<>();
            String change=op(work,"sub i32 "+value+", "+old);
            String total=op(work,"mul i32 "+change+", "+scale);
            String result=op(work,"add i32 "+old+", "+total);
            body.lines.set(position,"store i32 "+result+", ptr "+dest);
            body.lines.addAll(position,work);
        }
        tail.lines.set(0,inc+" = add i32 "+visits+", 0");
        return true;
    }
}

final class SparseResult {
    private static final Pattern STORE=Pattern.compile("store i32 ([^,]+), ptr (%\\w+)");
    private static final Pattern LOAD=Pattern.compile("load i32, ptr (%\\w+)");
    private final Optimizer ir;
    SparseResult(Optimizer ir) { this.ir=ir; }

    private static boolean ordinary(String rhs) {
        if (ARRAY_GEP.matcher(rhs).matches() || LOAD.matcher(rhs).matches() ||
                CHOICE.matcher(rhs).matches() || COMPARE.matcher(rhs).matches() ||
                rhs.startsWith("zext i1 ") || rhs.startsWith("sext i1 ")) return true;
        Matcher m=BINARY.matcher(rhs);
        if (!m.matches()) return false;
        Integer b=constant(m.group(3));
        return switch (m.group(1)) {
            case "sdiv","srem" -> b!=null && b!=0 && b!=-1;
            case "shl" -> b!=null && b>=0 && b<32;
            default -> true;
        };
    }

    boolean apply(Map<String,BasicBlock> blocks,Loop loop,BasicBlock exit,int step,boolean inclusive,
                  Set<String> local) {
        BasicBlock head=loop.head(),body=loop.body();
        if (exit==head || exit==body || exit==loop.before() || exit.predecessors.size()!=1 ||
                head.lines.size()!=3 || body.lines.size()>36 || head.lines.get(0).contains("undef")) return false;
        Integer init=constant(loop.start()),limit=constant(loop.limit());
        if (init==null || limit==null || (step!=1 && step!=-1)) return false;
        long end=(long)limit+(inclusive?step:0),trips=(end-init)*step;
        if (trips<8 || end>Integer.MAX_VALUE || end<Integer.MIN_VALUE) return false;
        int low=Math.min(init,(int)end-step);
        String target=null;
        Map<String,String> defs=new HashMap<>();
        for (String line:loop.instructions()) {
            if (line.contains("undef") || line.contains("poison")) return false;
            int cut=line.indexOf(" = ");
            if (cut>0) {
                String rhs=line.substring(cut+3);
                if (!ordinary(rhs)) return false;
                defs.put(line.substring(0,cut),rhs);
            } else {
                Matcher put=STORE.matcher(line);
                if (target!=null || !put.matches()) return false;
                target=put.group(2);
            }
        }
        Matcher addr=ARRAY_GEP.matcher(defs.getOrDefault(target,""));
        if (!addr.matches() || !addr.group(3).equals(loop.index())) return false;
        String type=addr.group(1),base=addr.group(2);
        Integer length=constant(type.substring(1,type.indexOf(' ')));
        String decl=base+" = alloca "+type;
        if (length==null || low<0 || low+trips>length ||
                !blocks.get("entry").lines.contains(decl)) return false;

        Map<String,String> addresses=new HashMap<>();
        for (BasicBlock b:blocks.values()) for (String line:b.lines) {
            if (line.equals(decl) || !line.contains(base)) continue;
            Matcher token=REGISTER.matcher(line);
            while (token.find()) if (token.group().equals(base)) {
                int cut=line.indexOf(" = ");
                if (cut<1) return false;
                Matcher g=ARRAY_GEP.matcher(line.substring(cut+3));
                if (!g.matches() || !g.group(1).equals(type) || !g.group(2).equals(base)
                        || g.group(3).equals("undef") || g.group(3).equals("poison")) return false;
                addresses.put(line.substring(0,cut),g.group(3));
            }
        }
        Map<String,String> demands=new HashMap<>();
        for (BasicBlock b:blocks.values()) {
            boolean effect=false;
            for (String line:b.lines) {
                int cut=line.indexOf(" = ");
                String rhs=cut<0?line:line.substring(cut+3);
                Matcher use=REGISTER.matcher(rhs);
                while (use.find()) {
                    String v=use.group();
                    if (b!=body && b!=head && local.contains(v)) return false;
                    if (!addresses.containsKey(v)) continue;
                    if (STORE.matcher(line).matches() && line.endsWith(", ptr "+v)) continue;
                    if (b!=exit || effect || cut<1 || !LOAD.matcher(rhs).matches()) return false;
                    demands.put(line,addresses.get(v));
                }
                if (b==exit && (cut<0 || !ordinary(rhs))) effect=true;
            }
        }
        if (demands.isEmpty() || demands.size()>4 || 4*demands.size()>trips) return false;

        List<String> result=new ArrayList<>();
        for (String line:exit.lines) {
            String index=demands.get(line);
            if (index!=null) {
                String delta=ir.emit(result,"sub i32 "+index+", "+low);
                String in=ir.emit(result,"icmp ult i32 "+delta+", "+trips);
                String safe=ir.emit(result,"select i1 "+in+", i32 "+index+", i32 "+low);
                Map<String,String> names=new HashMap<>();
                names.put(loop.index(),safe);
                names.put(loop.condition(),"true");
                for (String op:loop.instructions()) {
                    int cut=op.indexOf(" = ");
                    if (cut<0) result.add(renameValues(op,names));
                    else {
                        String value=ir.emit(result,renameValues(op.substring(cut+3),names));
                        names.put(op.substring(0,cut),value);
                    }
                }
            }
            result.add(line);
        }
        exit.lines.clear();
        exit.lines.addAll(result);
        String condition=loop.condition();
        head.lines.clear();
        head.lines.add(loop.index()+" = add i32 0, "+end);
        head.lines.add(condition+" = icmp ne i32 0, 0");
        head.lines.add("br label %"+exit.name);
        blocks.remove(body.name);
        return true;
    }
}
