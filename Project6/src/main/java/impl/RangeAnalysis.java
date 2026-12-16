package impl;

import java.util.*;
import java.util.regex.*;
import static impl.IR.*;

// Export only facts valid on every incoming path. Unknown i32 values start at the full interval.
final class RangeAnalysis {
    private final Optimizer ir;
    RangeAnalysis(Optimizer ir) { this.ir = ir; }

    private Span selectedRange(Map<String,Span> known,Map<String,String> expr,String rhs,int depth) {
        Matcher pick=CHOICE.matcher(rhs);
        if (depth==0 || !pick.matches()) return Span.infer(known,rhs);
        Matcher cmp=COMPARE.matcher(expr.getOrDefault(pick.group(1),""));
        if (!cmp.matches() || !cmp.group(1).startsWith("s") || !cmp.group(2).startsWith("%"))
            return Span.infer(known,rhs);
        Integer k=constant(cmp.group(3));
        if (k==null) return Span.infer(known,rhs);
        String input=cmp.group(2),op=cmp.group(1);
        boolean lower=op.startsWith("sl");
        long split=k.longValue()+((op.equals("sle") || op.equals("sgt"))?1L:0L);
        Span previous=known.get(input), original=Span.get(known,input), answer=null;
        try {
            for (int i=2;i<=3;i++) {
                long lo=original.lo(), hi=original.hi();
                if ((i==2)==lower) hi=Math.min(hi,split-1);
                else lo=Math.max(lo,split);
                if (lo>hi) continue;
                known.put(input,new Span(lo,hi));
                String value=pick.group(i), definition=expr.getOrDefault(value,"");
                Span range=Span.get(known,value);
                if (definition.startsWith("select i1 ") || BINARY.matcher(definition).matches()) {
                    Span branch=selectedRange(known,expr,definition,depth-1);
                    long left=Math.max(branch.lo(),range.lo()), right=Math.min(branch.hi(),range.hi());
                    if (left<=right) range=new Span(left,right);
                }
                answer=answer==null?range:answer.union(range);
            }
        } finally {
            if (previous==null) known.remove(input);
            else known.put(input,previous);
        }
        return answer==null?Span.FULL:answer;
    }

    private static final Pattern GLOBAL_ARRAY=Pattern.compile("(@global\\.\\w+) = global (\\[\\d+ x i32\\]) zeroinitializer");
    private static final Pattern ARRAY_USE=Pattern.compile("%[\\w.$]+|@global\\.\\w+");

    void boundGlobalArrays(String[] module) {
        ir.globalRanges.clear();
        Map<String,String> arrays=new LinkedHashMap<>();
        for (String line:module) {
            Matcher decl=GLOBAL_ARRAY.matcher(line);
            if (decl.matches()) arrays.put(decl.group(1),decl.group(2));
        }
        if (arrays.isEmpty()) return;
        BasicBlock code=new BasicBlock("module");
        for (String line:module) if (line.startsWith("  ")) code.lines.add(line.trim());
        arrayRanges(arrays,List.of(code),true,Map.of());
    }

    Map<String,Span> countedRanges(Map<String,BasicBlock> blocks) {
        Map<String,Span> facts=new LinkedHashMap<>();
        for (BasicBlock head:blocks.values()) {
            if (head.predecessors.size()!=2 || head.lines.size()<3) continue;
            Matcher br=COND.matcher(terminator(head));
            if (!br.matches() || br.group(2).equals(br.group(3))) continue;
            BasicBlock body=blocks.get(br.group(2));
            if (body==head || body.predecessors.size()!=1 || !head.predecessors.contains(body)
                    || !terminator(body).equals("br label %"+head.name)) continue;
            BasicBlock before=head.predecessors.get(head.predecessors.get(0)==body?1:0);
            if (before==head || before==body) continue;
            String cmp=head.lines.get(head.lines.size()-2);
            if (!cmp.startsWith(br.group(1)+" = ")) continue;
            Matcher m=COMPARE.matcher(cmp.substring(cmp.indexOf(" = ")+3));
            if (!m.matches()) continue;
            Integer limit=constant(m.group(3));
            if (limit==null) continue;
            String index=m.group(2),pred=m.group(1);
            int step=switch(pred) { case "slt","sle" -> 1; case "sgt","sge" -> -1; default -> 0; };
            if (step==0) continue;
            long end=limit.longValue()+(pred.endsWith("e")?step:0);
            if (end<Integer.MIN_VALUE || end>Integer.MAX_VALUE) continue;
            for (String line:head.lines) {
                if (!line.startsWith(index+" = phi i32 ")) continue;
                String a=edgeValue(line,before.name),b=edgeValue(line,body.name);
                if (a==null || b==null || constant(a)==null) break;
                int start=constant(a);
                if (body.lines.contains(b+" = add i32 "+index+", "+step)
                        || body.lines.contains(b+" = sub i32 "+index+", "+(-step)))
                    facts.put(index,new Span(Math.min(start,end),Math.max(start,end)));
                break;
            }
        }
        return facts;
    }

    void boundArrayLoads(Map<String,BasicBlock> blocks,Map<String,Span> indices) {
        ir.privateLoads.clear();
        Map<String,String> arrays=new LinkedHashMap<>();
        for (String line:blocks.get("entry").lines) {
            Matcher decl=LOCAL_ARRAY.matcher(line);
            if (decl.matches()) arrays.put(decl.group(1),decl.group(2));
        }
        if (arrays.isEmpty() && ir.globalRanges.isEmpty()) return;
        arrayRanges(arrays,blocks.values(),false,indices);
    }

    private void proveArraySigns(Set<String> arrays,Map<String,String> owner,
                                 Map<String,String> reads,Map<String,Span> stored,
                                 Collection<BasicBlock> blocks,Map<String,Span> initial) {
        Map<String,Span> proposed=new LinkedHashMap<>();
        for (String name:arrays) {
            Span s=stored.get(name);
            if (s!=null && s.lo()<0 && s.hi()>=0 && !s.equals(Span.FULL))
                proposed.put(name,new Span(0,s.hi()));
        }
        for (int round=0;round<4 && !proposed.isEmpty();round++) {
            Map<String,Span> facts=new LinkedHashMap<>(initial);
            for (var r:reads.entrySet()) {
                String base=r.getValue();
                Span s=proposed.get(base);
                if (s!=null) facts.put(r.getKey(),s);
                else if (arrays.contains(base) && stored.containsKey(base))
                    facts.put(r.getKey(),stored.get(base).union(new Span(0,0)));
            }
            Set<String> rejected=new HashSet<>();
            for (BasicBlock b:blocks) for (String line:b.lines) {
                int at=line.indexOf(" = ");
                if (at>=0) {
                    String key=line.substring(0,at);
                    if (!facts.containsKey(key)) facts.put(key,Span.infer(facts,line.substring(at+3)));
                    continue;
                }
                Matcher store=WRITE32.matcher(line);
                if (!store.matches()) continue;
                String base=owner.get(store.group(2));
                Span goal=proposed.get(base);
                if (goal==null) continue;
                Span value=Span.get(facts,store.group(1));
                if (value.lo()<goal.lo() || value.hi()>goal.hi()) rejected.add(base);
            }
            if (rejected.isEmpty()) {
                stored.putAll(proposed);
                return;
            }
            proposed.keySet().removeAll(rejected);
        }
    }

    private void arrayRanges(Map<String,String> arrays,Collection<BasicBlock> blocks,boolean module,
                             Map<String,Span> indices) {
        Map<String,String> owner=new LinkedHashMap<>();
        Map<String,Span> values=new LinkedHashMap<>(indices), stored=new LinkedHashMap<>();
        for (BasicBlock b:blocks) for (String line:b.lines) {
            int eq=line.indexOf(" = ");
            if (eq<0) continue;
            String name=line.substring(0,eq), rhs=line.substring(eq+3);
            Matcher gep=ARRAY_GEP.matcher(rhs);
            if (gep.matches() && (gep.group(1).equals(arrays.get(gep.group(2))) ||
                    (!module && ir.globalRanges.containsKey(gep.group(2)))))
                owner.put(name,gep.group(2));
            Span value=Span.infer(values,rhs);
            if (!value.equals(Span.FULL)) values.putIfAbsent(name,value);
        }
        if (owner.isEmpty()) return;
        Map<String,String> reads=new LinkedHashMap<>();
        for (BasicBlock b:blocks) for (String line:b.lines) {
            int eq=line.indexOf(" = ");
            String rhs=eq<0?line:line.substring(eq+3);
            Matcher write=WRITE32.matcher(line), read=READ32.matcher(line);
            String allowed=eq<0?null:owner.get(line.substring(0,eq));
            if (write.matches() && owner.containsKey(write.group(2))) {
                allowed=write.group(2);
                stored.merge(owner.get(allowed),Span.get(values,write.group(1)),Span::union);
            } else if (read.matches() && owner.containsKey(read.group(2))) {
                allowed=read.group(2);
                reads.put(read.group(1),owner.get(allowed));
            }
            Matcher use=ARRAY_USE.matcher(rhs);
            while (use.find()) {
                String operand=use.group();
                if (operand.equals(allowed)) continue;
                arrays.remove(owner.getOrDefault(operand,operand));
            }
        }
        proveArraySigns(arrays.keySet(),owner,reads,stored,blocks,indices);
        if (module) {
            for (String base:arrays.keySet()) {
                Span zero=new Span(0,0), span=stored.getOrDefault(base,zero).union(zero);
                if (!span.equals(Span.FULL)) ir.globalRanges.put(base,span);
                ir.compact.consider(base,arrays.get(base),span.lo(),span.hi());
            }
            return;
        }
        for (var e:arrays.entrySet()) {
            Span span=stored.get(e.getKey());
            if (span!=null) ir.compact.consider(e.getKey(),e.getValue(),Math.min(span.lo(),0),Math.max(span.hi(),0));
        }
        reads.forEach((name,base)->{
            if (ir.globalRanges.containsKey(base)) ir.privateLoads.put(name,ir.globalRanges.get(base));
            Span possible=stored.get(base);
            if (arrays.containsKey(base) && possible!=null && !possible.equals(Span.FULL))
                ir.privateLoads.put(name,possible.union(new Span(0,0)));
        });
    }

    void useEdgeConstants(Map<String,BasicBlock> blocks) {
        for (BasicBlock p:blocks.values()) {
            Matcher branch=COND.matcher(terminator(p));
            if (!branch.matches() || branch.group(2).equals(branch.group(3))) continue;
            String prefix=branch.group(1)+" = ";
            for (String line:p.lines) {
                if (!line.startsWith(prefix)) continue;
                Matcher m=COMPARE.matcher(line.substring(prefix.length()));
                if (!m.matches() || !(m.group(1).equals("eq") || m.group(1).equals("ne"))) break;
                boolean left=m.group(2).startsWith("%");
                String x=m.group(left?2:3),k=m.group(left?3:2);
                if (!x.startsWith("%") || constant(k)==null) break;
                BasicBlock child=blocks.get(branch.group(m.group(1).equals("eq")?2:3));
                if (child==null || child==p || child.predecessors.size()!=1
                        || child.predecessors.get(0)!=p) break;
                Map<String,String> value=Map.of(x,k);
                for (int i=0;i<child.lines.size();i++) {
                    String use=child.lines.get(i);
                    if (!use.contains(x) || use.contains(" = phi ")) continue;
                    int at=use.indexOf(" = ");
                    if (at>=0) at+=3;
                    else at=0;
                    child.lines.set(i,use.substring(0,at)+renameValues(use.substring(at),value));
                }
                break;
            }
        }
    }

    void simplifyComparisons(Map<String,BasicBlock> blocks,Map<String,String> aliases,Map<String,Span> facts) {
        if (facts.isEmpty()) return;
        int before=aliases.size();
        for (BasicBlock block:blocks.values()) for (String line:block.lines) {
            int at=line.indexOf(" = icmp ");
            if (at<0) continue;
            Matcher m=COMPARE.matcher(line.substring(at+3));
            if (!m.matches()) continue;
            Span a=Span.get(facts,m.group(2)), b=Span.get(facts,m.group(3));
            String answer=switch(m.group(1)) {
                case "slt" -> a.hi()<b.lo()?"true":a.lo()>=b.hi()?"false":null;
                case "sle" -> a.hi()<=b.lo()?"true":a.lo()>b.hi()?"false":null;
                case "sgt" -> a.lo()>b.hi()?"true":a.hi()<=b.lo()?"false":null;
                case "sge" -> a.lo()>=b.hi()?"true":a.hi()<b.lo()?"false":null;
                case "eq","ne" -> {
                    boolean equal=a.lo()==a.hi() && a.lo()==b.lo() && a.hi()==b.hi();
                    yield equal || a.hi()<b.lo() || b.hi()<a.lo() ? Boolean.toString(equal==m.group(1).equals("eq")) : null;
                }
                default -> null;
            };
            if (answer!=null) aliases.put(line.substring(0,at),answer);
        }
        if (aliases.size()==before) return;
        ir.flow.simplify(blocks.values(),aliases);
        ir.flow.cleanControlFlow(blocks);
        ir.flow.simplify(blocks.values(),aliases);
        ir.flow.eliminateDead(blocks.values());
    }

    private static final Pattern LOCAL_ARRAY=Pattern.compile("(%\\w+) = alloca (\\[\\d+ x i32\\])");

    void exitRanges(Map<String,BasicBlock> blocks,Map<String,Span> result) {
        Map<String,Span> ranges=new LinkedHashMap<>(result);
        inferBounds(blocks.values(),ranges);
        record Edge(String from,String to,String name) {}
        Map<Edge,Span> refined=new LinkedHashMap<>();
        for (BasicBlock head:blocks.values()) {
            if (head.predecessors.size()!=2 || !head.lines.get(0).contains(" = phi i32 ")) continue;
            Matcher branch=COND.matcher(terminator(head));
            if (!branch.matches() || branch.group(2).equals(branch.group(3))) continue;
            for (int j=0;j<2;j++) {
                BasicBlock pred=head.predecessors.get(j);
                String taken=ir.flow.firstSuccessor(head,pred);
                if (taken==null) continue;
                String other=head.predecessors.get(1-j).name;
                String target=branch.group(taken.equals(branch.group(2))?3:2);
                for (String line:head.lines) {
                    int at=line.indexOf(" = phi i32 ");
                    if (at<0) break;
                    String input=edgeValue(line,other),name=line.substring(0,at);
                    if (input==null) continue;
                    Span bound=Span.get(ranges,input);
                    if (!bound.equals(Span.FULL)) refined.put(new Edge(head.name,target,name),bound);
                }
            }
        }
        if (refined.isEmpty()) return;
        for (BasicBlock dest:blocks.values()) for (String line:dest.lines) {
            int at=line.indexOf(" = phi i32 ");
            if (at<0) break;
            Matcher incoming=INCOMING.matcher(line);
            boolean changed=false;
            Span join=null;
            while (incoming.find()) {
                String v=incoming.group(1);
                BasicBlock src=blocks.get(incoming.group(2));
                Span edge=refined.get(new Edge(src.name,dest.name,v));
                if (edge==null && src.predecessors.size()==1)
                    edge=refined.get(new Edge(src.predecessors.get(0).name,src.name,v));
                if (edge==null) edge=Span.get(ranges,v);
                else changed=true;
                join=join==null?edge:join.union(edge);
            }
            if (changed && !join.equals(Span.FULL)) result.put(line.substring(0,at),join);
        }
    }

    void inferBounds(Collection<BasicBlock> blocks, Map<String,Span> known) {
        Map<String,String> definitions=new LinkedHashMap<>();
        for (BasicBlock block:blocks) for (String line:block.lines) {
            int eq=line.indexOf(" = ");
            if (eq>=0) definitions.put(line.substring(0,eq),line.substring(eq+3));
        }
        for (int i=0;i<4;i++) {
            boolean changed=false;
            for (BasicBlock block:blocks) for (String line:block.lines) {
                int eq=line.indexOf(" = ");
                if (eq<0) continue;
                String name=line.substring(0,eq);
                String rhs=definitions.get(name);
                Span a=known.getOrDefault(name,Span.FULL);
                Span b=rhs.startsWith("select i1 ")?selectedRange(known,definitions,rhs,4):Span.infer(known,rhs);
                long lo=Math.max(a.lo(),b.lo()), hi=Math.min(a.hi(),b.hi());
                if (lo<=hi && (lo>a.lo() || hi<a.hi())) {
                    known.put(name,new Span(lo,hi));
                    changed=true;
                }
            }
            if (!changed) break;
        }
    }

    boolean boundPhiChains(Collection<BasicBlock> blocks,Map<String,Span> known) {
        Map<String,List<String>> incoming=new LinkedHashMap<>();
        for (BasicBlock block:blocks) for (String line:block.lines) {
            int at=line.indexOf(" = phi i32 ");
            if (at<0) break;
            List<String> sources=new ArrayList<>();
            Matcher m=INCOMING.matcher(line);
            while (m.find()) sources.add(m.group(1));
            if (!sources.isEmpty()) incoming.put(line.substring(0,at),sources);
        }
        boolean changed=false;
        for (String name:incoming.keySet()) {
            if (known.containsKey(name) || incoming.get(name).stream().noneMatch(incoming::containsKey)) continue;
            Set<String> seen=new HashSet<>();
            Deque<String> todo=new ArrayDeque<>();
            todo.push(name);
            Span range=null;
            while (!todo.isEmpty() && seen.size()<48) {
                String item=todo.pop();
                if (!seen.add(item)) continue;
                if (incoming.containsKey(item) && !known.containsKey(item)) {
                    todo.addAll(incoming.get(item));
                } else {
                    Span r=Span.get(known,item);
                    range=range==null?r:range.union(r);
                    if (range.equals(Span.FULL)) break;
                }
            }
            if (todo.isEmpty() && range!=null && !range.equals(Span.FULL)) {
                known.put(name,range);
                changed=true;
            }
        }
        return changed;
    }

    void refineArithmetic(Map<String,BasicBlock> blocks,Map<String,Span> known) {
        rebuildPredecessors(blocks);
        for (BasicBlock block:blocks.values()) {
            if (block.predecessors.size()!=1 || block.name.equals("entry")) continue;
            BasicBlock pred=block.predecessors.get(0);
            Matcher branch=COND.matcher(terminator(pred));
            if (pred==block || !branch.matches() || branch.group(2).equals(branch.group(3))) continue;
            boolean yes=branch.group(2).equals(block.name);
            String prefix=branch.group(1)+" = ";
            String input=null;
            Span edge=null;
            for (String line:pred.lines) {
                if (!line.startsWith(prefix)) continue;
                Matcher cmp=COMPARE.matcher(line.substring(prefix.length()));
                if (!cmp.matches()) break;
                boolean left=cmp.group(2).startsWith("%");
                String x=cmp.group(left?2:3),op=cmp.group(1);
                Integer k=constant(cmp.group(left?3:2));
                if (k==null || !x.startsWith("%")) break;
                long lo=Integer.MIN_VALUE,hi=Integer.MAX_VALUE;
                boolean strict=op.endsWith("t");
                if (op.equals("eq") || op.equals("ne")) {
                    if (yes!=op.equals("eq")) break;
                    lo=hi=k;
                } else {
                    boolean smaller=op.startsWith("sl")==left;
                    long delta=strict==yes?1:0;
                    if (smaller==yes) hi=(long)k-delta;
                    else lo=(long)k+delta;
                }
                Span before=Span.get(known,x);
                lo=Math.max(before.lo(),lo);
                hi=Math.min(before.hi(),hi);
                if (lo<=hi && (lo>before.lo() || hi<before.hi())) {
                    input=x;
                    edge=new Span(lo,hi);
                }
                break;
            }
            if (edge==null) continue;
            Map<String,Span> local=new LinkedHashMap<>();
            local.put(input,edge);
            for (String line:block.lines) {
                int at=line.indexOf(" = ");
                if (at<0) continue;
                String rhs=line.substring(at+3),name=line.substring(0,at);
                Matcher op=BINARY.matcher(rhs);
                if (!op.matches() || !(local.containsKey(op.group(2)) || local.containsKey(op.group(3)))) continue;
                Span a=local.getOrDefault(op.group(2),Span.get(known,op.group(2)));
                Span b=local.getOrDefault(op.group(3),Span.get(known,op.group(3)));
                Map<String,Span> args=new LinkedHashMap<>();
                args.put(op.group(2),a);
                args.put(op.group(3),b);
                Span value=Span.infer(args,rhs),old=Span.get(known,name);
                long lo=Math.max(old.lo(),value.lo()),hi=Math.min(old.hi(),value.hi());
                if (lo>hi || (lo==old.lo() && hi==old.hi())) continue;
                Span narrowed=new Span(lo,hi);
                local.put(name,narrowed);
                known.put(name,narrowed);
            }
        }
    }

    Map<String,Span> inductionRanges(Loop l,Set<String> guarded) {
        return inductionRanges(l,guarded,Map.of());
    }

    private int possibleMax(Loop l,Map<String,String> expr,String value,Set<String> visiting,int depth) {
        if (depth>8 || value==null) return -1;
        if (visiting.contains(value)) return 0;
        if (l.next().containsKey(value)) {
            if (value.equals(l.index())) return -1;
            visiting.add(value);
            int max=possibleMax(l,expr,l.next().get(value),visiting,depth+1);
            visiting.remove(value);
            return max;
        }
        String rhs=expr.getOrDefault(value,"");
        Matcher rem=BINARY.matcher(rhs);
        if (rem.matches() && rem.group(1).equals("srem")) {
            Integer d=constant(rem.group(3));
            return d!=null && Math.abs((long)d)>1?(int)(Math.abs((long)d)-1):-1;
        }
        Matcher select=CHOICE.matcher(rhs);
        if (!select.matches()) return -1;
        int a=possibleMax(l,expr,select.group(2),visiting,depth+1);
        int b=possibleMax(l,expr,select.group(3),visiting,depth+1);
        return a>=0 && b>=0?Math.max(a,b):-1;
    }

    Map<String,Span> inductionRanges(Loop l,Set<String> guarded,Map<String,Span> proven) {
        return inductionRanges(l,guarded,proven,null);
    }

    Map<String,Span> inductionRanges(Loop l,Set<String> guarded,Map<String,Span> proven,Span bodyIndex) {
        Map<String,Span> ranges=new LinkedHashMap<>(), defs=new LinkedHashMap<>();
        Map<String,String> expr=new LinkedHashMap<>();
        for (String line:l.instructions()) {
            int eq=line.indexOf(" = ");
            if (eq>=0) expr.put(line.substring(0,eq),line.substring(eq+3));
        }
        for (String key:l.initial().keySet()) {
            if (key.equals(l.index())) continue;
            int max=possibleMax(l,expr,key,new HashSet<>(),0);
            if (max<0 && expr.getOrDefault(l.next().get(key),"").startsWith("select i1 ")) {
                int hint=0;
                for (String rhs:expr.values()) {
                    Matcher test=COMPARE.matcher(rhs);
                    if (!test.matches() || !test.group(1).startsWith("s")) continue;
                    Integer limit=constant(test.group(3));
                    if (limit!=null && limit>0 && limit<(1<<28)) hint=Math.max(hint,limit);
                }
                if (hint>0) max=4*Integer.highestOneBit(hint)-1;
            }
            if (max<=0) continue;
            Integer seed=constant(l.initial().get(key));
            if (seed!=null && seed<0) continue;
            if (seed!=null) max=Math.max(max,seed);
            if (seed==null && !l.initial().get(key).startsWith("%")) continue;
            ranges.put(key,new Span(0,max));
        }
        while (!ranges.isEmpty()) {
            defs.clear();
            defs.putAll(ranges);
            defs.putAll(proven);
            Integer start=constant(l.start()), end=constant(l.limit());
            if (bodyIndex!=null) defs.put(l.index(),bodyIndex);
            else if (start!=null && start>=0) defs.put(l.index(),new Span(0,end==null || end<=0?Integer.MAX_VALUE-1L:end-1L));
            expr.forEach((name,rhs)->defs.put(name,proven.getOrDefault(name,
                    rhs.startsWith("select i1 ")?selectedRange(defs,expr,rhs,4):Span.infer(defs,rhs))));
            boolean dropped=ranges.entrySet().removeIf(e->{
                Span r=Span.get(defs,l.next().get(e.getKey()));
                return r.lo()<0 || r.hi()>e.getValue().hi();
            });
            if (!dropped) break;
        }
        for (String key:ranges.keySet())
            if (constant(l.initial().get(key))==null) guarded.add(key);
        return ranges;
    }

    Map<String,Span> specializeRanges(Loop l,BasicBlock fast,BasicBlock batch,Map<String,String> fastNames,
                                  Map<String,Span> bounds,Span bodyIndex) {
        if (!terminator(l.before()).equals("br label %"+fast.name)) return Map.of();
        Set<String> guarded=new LinkedHashSet<>();
        Map<String,Span> ranges=inductionRanges(l,guarded,Map.of(),bodyIndex);
        Map<String,Span> inputs=new LinkedHashMap<>();
        if (ranges.isEmpty() && l.instructions().size()<=32
                && l.instructions().stream().anyMatch(line->line.contains(" = srem "))) {
            Set<String> local=new HashSet<>(l.initial().keySet());
            local.add(l.condition());
            for (String line:l.instructions()) {
                int eq=line.indexOf(" = ");
                if (eq<0) continue;
                local.add(line.substring(0,eq));
                Matcher op=BINARY.matcher(line.substring(eq+3));
                if (op.matches()) for (String v:List.of(op.group(2),op.group(3)))
                    if (v.startsWith("%") && !local.contains(v)) inputs.put(v,new Span(0,65535));
            }
            if (inputs.size()>2 || inputs.isEmpty()) return Map.of();
            ranges=inductionRanges(l,guarded,inputs,bodyIndex);
        }
        if (ranges.isEmpty()) return Map.of();
        boolean checked=!guarded.isEmpty() || !inputs.isEmpty();
        if (checked) {
            if (guarded.size()+inputs.size()>3 || l.instructions().size()>32) return Map.of();
            List<String> check=l.before().lines;
            check.remove(check.size()-1);
            String valid=null;
            Map<String,String> copies=new LinkedHashMap<>();
            for (var e:inputs.entrySet()) {
                String copy=ir.emit(check,"and i32 "+e.getKey()+", "+e.getValue().hi());
                copies.put(e.getKey(),copy);
                bounds.put(copy,e.getValue());
                String small=ir.emit(check,"icmp eq i32 "+copy+", "+e.getKey());
                valid=valid==null?small:ir.emit(check,"and i1 "+valid+", "+small);
            }
            if (!copies.isEmpty()) batch.lines.replaceAll(s->renameValues(s,copies));
            for (String key:guarded) {
                String small=ir.emit(check,"icmp ule i32 "+l.initial().get(key)+", "+ranges.get(key).hi());
                valid=valid==null?small:ir.emit(check,"and i1 "+valid+", "+small);
            }
            check.add("br i1 "+valid+", label %"+fast.name+", label %"+l.head().name);
            for (int i=0;i<l.head().lines.size();i++) {
                String line=l.head().lines.get(i);
                if (!line.contains(" = phi i32 ")) break;
                String key=line.substring(0,line.indexOf(" = "));
                l.head().lines.set(i,line+", [ "+l.initial().get(key)+", %"+l.before().name+" ]");
            }
        }
        for (var entry:ranges.entrySet()) {
            bounds.put(fastNames.get(entry.getKey()),entry.getValue());
            if (!checked) bounds.put(entry.getKey(),entry.getValue());
        }
        if (guarded.isEmpty() || !inputs.isEmpty()) return Map.of();
        return ranges;
    }

    void retryRanges(Map<String,BasicBlock> blocks,Loop l,BasicBlock fast,Map<String,String> wide,
                             Map<String,Span> ranges,int width) {
        if (ranges.isEmpty() || !l.start().equals("0") || l.instructions().size()>22
                || l.limit().equals("undef") || l.initial().containsValue("undef")) return;
        String edge=terminator(l.before());
        String fallback=", label %"+l.head().name;
        if (!edge.endsWith(", label %"+fast.name+fallback)) return;
        int n=l.initial().size();
        if (fast.lines.size()<=n || fast.lines.get(n).contains(" = phi ")) return;
        int i=0;
        for (String key:l.initial().keySet()) {
            String group=fast.lines.get(i),scalar=l.head().lines.get(i++);
            if (!group.startsWith(wide.get(key)+" = phi i32 ") || !scalar.startsWith(key+" = phi i32 ")
                    || !l.initial().get(key).equals(edgeValue(group,l.before().name))
                    || !l.initial().get(key).equals(edgeValue(scalar,l.before().name))) return;
        }
        for (String line:l.instructions()) {
            int at=line.indexOf(" = ");
            if (at<=0 || line.contains("undef") || line.contains("poison")) return;
            String rhs=line.substring(at+3);
            if (!BINARY.matcher(rhs).matches() && !CHOICE.matcher(rhs).matches()
                    && !COMPARE.matcher(rhs).matches() && !rhs.startsWith("zext ")) return;
        }
        int prefix=width*1;
        Integer trips=constant(l.limit());
        if (trips!=null && trips<prefix+width) return;
        int chains=0;
        for (String line:l.instructions()) if (line.contains(" = srem i32 ")) chains++;
        if (chains<2) return;
        BasicBlock pre=new BasicBlock("p6again"+ir.nextOptimized++);
        BasicBlock step=new BasicBlock("p6warmup"+ir.nextOptimized++);
        BasicBlock check=new BasicBlock("p6recheck"+ir.nextOptimized++);
        List<String> code=l.before().lines;
        code.set(code.size()-1,edge.substring(0,edge.length()-fallback.length())+", label %"+pre.name);
        String enough=ir.emit(pre.lines,"icmp sge i32 "+l.limit()+", "+(prefix+width));
        pre.lines.add("br i1 "+enough+", label %"+step.name+", label %"+l.head().name);
        Map<String,String> names=new LinkedHashMap<>();
        names.put(l.condition(),"true");
        for (String key:l.initial().keySet()) names.put(key,ir.fresh());
        for (String line:l.instructions()) names.put(line.substring(0,line.indexOf(" = ")),ir.fresh());
        String valid=null;
        i=0;
        for (String key:l.initial().keySet()) {
            String current=renameValues(l.next().get(key),names);
            step.lines.add(names.get(key)+" = phi i32 [ "+l.initial().get(key)+", %"+pre.name+" ], [ "+current+", %"+step.name+" ]");
            String incoming=", [ "+current+", %"+check.name+" ]";
            fast.lines.set(i,fast.lines.get(i)+incoming);
            l.head().lines.set(i,l.head().lines.get(i).replace(", %"+l.before().name+" ]",", %"+pre.name+" ]")+incoming);
            i++;
            if (ranges.containsKey(key)) {
                String ok=ir.emit(check.lines,"icmp ule i32 "+current+", "+ranges.get(key).hi());
                valid=valid==null?ok:ir.emit(check.lines,"and i1 "+valid+", "+ok);
            }
        }
        for (String line:l.instructions()) step.lines.add(renameValues(line,names));
        String j=renameValues(l.next().get(l.index()),names);
        String again=ir.emit(step.lines,"icmp ult i32 "+j+", "+prefix);
        step.lines.add("br i1 "+again+", label %"+step.name+", label %"+check.name);
        check.lines.add("br i1 "+valid+", label %"+fast.name+", label %"+l.head().name);
        for (BasicBlock b:List.of(pre,step,check)) blocks.put(b.name,b);
    }

}

final class MatrixLayout {
    private static final Pattern GLOBAL=Pattern.compile("(@global\\.\\w+) = global \\[(\\d+) x \\[(\\d+) x i32\\]\\] zeroinitializer");
    private static final Pattern LOCAL=Pattern.compile("(%\\w+) = alloca \\[(\\d+) x \\[(\\d+) x i32\\]\\]");
    private static final Pattern ROW=Pattern.compile("(%\\w+) = getelementptr \\[(\\d+) x \\[(\\d+) x i32\\]\\], ptr (\\S+), i32 0, i32 (\\S+)");
    private static final Pattern ITEM=Pattern.compile("(%\\w+) = getelementptr \\[(\\d+) x i32\\], ptr (\\S+), i32 0, i32 (\\S+)");
    private static final Pattern REF=Pattern.compile("@global\\.\\w+|%\\w+");
    private record Shape(String rows,String columns) {}
    private record Row(String base,String index) {}
    private final Optimizer ir;
    private final Map<String,Shape> globals=new LinkedHashMap<>();
    private final Map<String,String> declaredIn=new LinkedHashMap<>();
    private String current;

    MatrixLayout(Optimizer ir,String[] lines) {
        this.ir=ir;
        Map<String,Integer> owners=new HashMap<>();
        int owner=0;
        String header="";
        for (String line:lines) {
            if (line.startsWith("define ")) {owner++;header=line;}
            Matcher declaration=GLOBAL.matcher(line);
            if (declaration.matches()) {
                globals.put(declaration.group(1),new Shape(declaration.group(2),declaration.group(3)));
            } else if (line.contains("@global.")) {
                Matcher ref=REF.matcher(line);
                while (ref.find()) if (ref.group().startsWith("@")) {
                    Integer previous=owners.putIfAbsent(ref.group(),owner);
                    declaredIn.putIfAbsent(ref.group(),header);
                    if (previous!=null && previous!=owner) globals.remove(ref.group());
                }
            }
        }
    }

    void enter(String header) { current=header; }

    void ranges(Map<String,BasicBlock> blocks,Map<String,Span> known,Map<String,Span> indices) {
        Map<String,Span> candidate=new LinkedHashMap<>();
        Span zero=new Span(0,0);
        for (String name:globals.keySet())
            if (current.equals(declaredIn.get(name))) candidate.put(name,zero);
        for (String line:blocks.get("entry").lines) {
            Matcher decl=LOCAL.matcher(line);
            if (decl.matches()) candidate.put(decl.group(1),zero);
        }
        if (candidate.isEmpty()) return;
        Map<String,String> rows=new LinkedHashMap<>(),cells=new LinkedHashMap<>(),reads=new LinkedHashMap<>();
        Map<String,List<String>> writes=new LinkedHashMap<>();
        for (BasicBlock b:blocks.values()) for (String s:b.lines) {
            Matcher m=ROW.matcher(s);
            if (m.matches() && candidate.containsKey(m.group(4))) rows.put(m.group(1),m.group(4));
        }
        for (BasicBlock b:blocks.values()) for (String s:b.lines) {
            Matcher m=ITEM.matcher(s);
            if (m.matches() && rows.containsKey(m.group(3))) cells.put(m.group(1),rows.get(m.group(3)));
        }
        if (cells.isEmpty()) return;
        for (BasicBlock b:blocks.values()) for (String s:b.lines) {
            int at=s.indexOf(" = ");
            String key=at<0?"":s.substring(0,at);
            Matcher r=READ32.matcher(s),w=WRITE32.matcher(s);
            String access=null;
            if (r.matches() && cells.containsKey(r.group(2))) {
                access=r.group(2);
                reads.put(key,cells.get(access));
            } else if (w.matches() && cells.containsKey(w.group(2))) {
                access=w.group(2);
                writes.computeIfAbsent(cells.get(access),v->new ArrayList<>()).add(w.group(1));
            }
            Matcher use=REGISTER.matcher(at<0?s:s.substring(at+3));
            while (use.find()) {
                String name=use.group();
                if (rows.containsKey(name) && !cells.containsKey(key)) candidate.remove(rows.get(name));
                if (cells.containsKey(name) && !name.equals(access)) candidate.remove(cells.get(name));
            }
            use=REF.matcher(at<0?s:s.substring(at+3));
            while (use.find()) if (!use.group().equals(rows.get(key))) candidate.remove(use.group());
        }
        candidate.keySet().retainAll(writes.keySet());
        if (candidate.isEmpty()) return;
        for (int round=0;round<8;round++) {
            Map<String,Span> facts=new LinkedHashMap<>(known);
            facts.putAll(indices);
            for (var e:reads.entrySet())
                if (candidate.containsKey(e.getValue())) facts.put(e.getKey(),candidate.get(e.getValue()));
            for (BasicBlock b:blocks.values()) for (String s:b.lines) {
                int at=s.indexOf(" = ");
                if (at<0) continue;
                String key=s.substring(0,at);
                if (!facts.containsKey(key)) facts.put(key,Span.infer(facts,s.substring(at+3)));
            }
            boolean changed=false;
            for (var e:candidate.entrySet()) {
                Span range=e.getValue();
                for (String value:writes.get(e.getKey())) range=range.union(Span.get(facts,value));
                if (!range.equals(e.getValue())) {
                    e.setValue(round>=5?Span.FULL:range);
                    changed=true;
                }
            }
            if (changed) continue;
            for (var r:reads.entrySet()) {
                Span s=candidate.get(r.getValue());
                if (s!=null && !s.equals(Span.FULL)) known.put(r.getKey(),s);
            }
            return;
        }
    }

    void apply(Map<String,BasicBlock> blocks,Map<String,Set<String>> loops) {
        if (loops.isEmpty()) return;
        Map<String,Shape> eligible=new LinkedHashMap<>(globals);
        for (String line:blocks.get("entry").lines) {
            Matcher decl=LOCAL.matcher(line);
            if (decl.matches()) eligible.put(decl.group(1),new Shape(decl.group(2),decl.group(3)));
        }
        if (eligible.isEmpty()) return;
        Map<String,Row> rows=new LinkedHashMap<>();
        for (BasicBlock b:blocks.values()) for (String line:b.lines) {
            Matcher row=ROW.matcher(line);
            if (row.matches() && eligible.containsKey(row.group(4))) {
                Shape shape=eligible.get(row.group(4));
                if (!shape.rows.equals(row.group(2)) || !shape.columns.equals(row.group(3))) {
                    eligible.remove(row.group(4));
                    continue;
                }
                rows.put(row.group(1),new Row(row.group(4),row.group(5)));
            }
        }
        if (rows.isEmpty()) return;

        Map<String,Long> score=new HashMap<>();
        for (BasicBlock b:blocks.values()) {
            BasicBlock inner=null;
            int depth=0, size=Integer.MAX_VALUE;
            for (var loop:loops.entrySet()) if (loop.getValue().contains(b.name)) {
                depth++;
                if (loop.getValue().size()<size) {
                    size=loop.getValue().size();
                    inner=blocks.get(loop.getKey());
                }
            }
            Set<String> carried=new HashSet<>();
            if (inner!=null) for (String line:inner.lines) {
                int at=line.indexOf(" = phi i32 ");
                if (at>0) carried.add(line.substring(0,at));
            }
            for (String line:b.lines) {
                int eq=line.indexOf(" = ");
                Matcher first=ROW.matcher(line), last=ITEM.matcher(line);
                String allowed=null;
                if (first.matches() && rows.containsKey(first.group(1))) allowed=first.group(4);
                if (last.matches() && rows.containsKey(last.group(3))) {
                    Row row=rows.get(last.group(3));
                    Shape shape=eligible.get(row.base);
                    if (shape==null) continue;
                    if (!last.group(2).equals(shape.columns)) { eligible.remove(row.base); continue; }
                    allowed=last.group(3);
                    boolean i=carried.contains(row.index), j=carried.contains(last.group(4));
                    if (i!=j) score.merge(row.base,(i?1L:-1L)<<Math.min(20,2*depth),Long::sum);
                }
                Matcher uses=REF.matcher(eq<0?line:line.substring(eq+3));
                while (uses.find()) {
                    String operand=uses.group();
                    if (operand.equals(allowed)) continue;
                    eligible.remove(operand);
                    if (rows.containsKey(operand)) eligible.remove(rows.get(operand).base);
                }
            }
        }
        eligible.keySet().removeIf(base->score.getOrDefault(base,0L)<=0);
        if (eligible.isEmpty()) return;
        for (BasicBlock b:blocks.values()) {
            List<String> replacement=new ArrayList<>();
            for (String line:b.lines) {
                Matcher first=ROW.matcher(line), last=ITEM.matcher(line);
                if (first.matches() && eligible.containsKey(first.group(4))) continue;
                if (last.matches()) {
                    Row row=rows.get(last.group(3));
                    if (row!=null && eligible.containsKey(row.base)) {
                        Shape shape=eligible.get(row.base);
                        String columns="["+shape.rows+" x i32]";
                        String p=ir.emit(replacement,"getelementptr ["+shape.columns+" x "+columns+"], ptr "
                                +row.base+", i32 0, i32 "+last.group(4));
                        line=last.group(1)+" = getelementptr "+columns+", ptr "+p+", i32 0, i32 "+row.index;
                    }
                }
                replacement.add(line);
            }
            b.lines=replacement;
        }
    }
}

final class CompactStorage {
    private static final Pattern USE=Pattern.compile("%[\\w.$]+|@global\\.\\w+");
    private static final Pattern GEP=Pattern.compile("getelementptr (\\[\\d+ x i32\\]|i32), ptr (\\S+), (.+)");
    private static final Pattern LOAD=Pattern.compile("load (i32|<\\d+ x i32>), ptr (\\S+?)(?:, align \\d+)?");
    private static final Pattern STORE=Pattern.compile("store (i32|<\\d+ x i32>) (.+), ptr (\\S+?)(?:, align \\d+)?");
    private static final class Layout {
        final String root,source,type,extend;
        boolean valid=true,declared=false;
        Layout(String root,String source,String type,boolean signed) {
            this.root=root;this.source=source;this.type=type;this.extend=signed?"sext":"zext";
        }
        String cast(String old) { return old.replace("i32",type); }
    }

    private record Change(int line,Layout layout,String text) {}
    private final Map<String,Layout> candidates=new LinkedHashMap<>();
    private final List<Change> changes=new ArrayList<>();
    private final Map<String,Layout> scanLayouts=new LinkedHashMap<>();

    void consider(String base,String source,long lo,long hi) {
        if (!base.startsWith("@global.") && !base.matches("%v\\d+")) return;
        Integer n=IR.constant(source.substring(1,source.indexOf(' ')));
        if (n==null) return;
        if (n>=256 && n<65536 && lo>=-32768 && hi<=(lo<0?32767:65535))
            scanLayouts.put(base,new Layout(base,source,"i16",lo<0));
        if (n<16384) return;
        boolean signed=lo<0;
        String type;
        if (lo>=-128 && hi<=(signed?127:255)) type="i8";
        else if (n>=65536 && lo>=-32768 && hi<=(signed?32767:65535)) type="i16";
        else return;
        candidates.put(base,new Layout(base,source,type,signed));
    }

    record Element(String type,boolean signed) {}

    Element scan(String base,IR.Span threshold,boolean preferHalfwords) {
        if (preferHalfwords && !candidates.containsKey(base)) {
            Layout d=scanLayouts.get(base);
            if (d!=null) {
                int lower=d.extend.equals("sext")?-32768:0;
                if (threshold.lo()>=lower && threshold.hi()<=lower+65535)
                    candidates.put(base,d);
            }
        }
        return comparison(base,threshold);
    }

    Element comparison(String base,IR.Span threshold) {
        Layout d=candidates.get(base);
        if (d==null) return null;
        boolean signed=d.extend.equals("sext");
        int half=d.type.equals("i8")?128:32768;
        if (threshold.lo()<(signed?-half:0) || threshold.hi()>=(signed?half:2*half)) return null;
        return new Element(d.type,signed);
    }

    private void inspect(String[] lines,int from,int end) {
        Map<String,Layout> pointers=new HashMap<>(candidates);
        boolean progress;
        do {
            progress=false;
            for (int i=from;i<end;i++) {
                if (!lines[i].contains(" = getelementptr ")) continue;
                String line=lines[i].trim();
                int at=line.indexOf(" = ");
                String dst=line.substring(0,at);
                if (pointers.containsKey(dst)) continue;
                Matcher p=GEP.matcher(line.substring(at+3));
                if (!p.matches()) continue;
                Layout layout=pointers.get(p.group(2));
                if (layout!=null) {
                    pointers.put(dst,layout);
                    progress=true;
                }
            }
        } while (progress);
        Map<String,Integer> mentions=new HashMap<>();
        for (int i=from;i<end;i++) {
            Matcher token=USE.matcher(lines[i]);
            while (token.find()) mentions.merge(token.group(),1,Integer::sum);
        }
        for (int i=from;i<end;i++) {
            String line=lines[i].trim();
            int at=line.indexOf(" = ");
            String rhs=at<0?line:line.substring(at+3);
            if (at>0) {
                Layout d=candidates.get(line.substring(0,at));
                if (d!=null) {
                    if (d.declared || !(rhs.equals("alloca "+d.source) ||
                            rhs.equals("global "+d.source+" zeroinitializer"))) d.valid=false;
                    d.declared=true;
                    changes.add(new Change(i,d,lines[i].replace(d.source,d.cast(d.source))));
                }
            }
            Matcher use=USE.matcher(rhs);
            while (use.find()) {
                String ptr=use.group();
                Layout d=pointers.get(ptr);
                if (d==null || !d.valid) continue;
                Matcher p=GEP.matcher(rhs),r=LOAD.matcher(rhs),w=STORE.matcher(rhs);
                String fresh="%p6.pack."+i;
                if (p.matches() && p.group(2).equals(ptr)
                        && (d.root.equals(ptr)?p.group(1).equals(d.source):p.group(1).equals("i32"))) {
                    String key="getelementptr "+p.group(1)+",";
                    changes.add(new Change(i,d,lines[i].replace(key,d.cast(key))));
                } else if (!d.root.equals(ptr) && r.matches() && ptr.equals(r.group(2))) {
                    String type=d.cast(r.group(1));
                    if (r.group(1).startsWith("<") && !r.group(1).equals("<4 x i32>")) {
                        String dst=line.substring(0,at);
                        String suffix=" = trunc "+r.group(1)+" "+dst+" to "+type;
                        if (i+1<end && lines[i+1].endsWith(suffix) && mentions.getOrDefault(dst,0)==2) {
                            String small=lines[i+1].substring(0,lines[i+1].length()-suffix.length());
                            changes.add(new Change(i,d,small+" = load "+type+", ptr "+ptr+", align 1"));
                            changes.add(new Change(i+1,d,""));
                        } else d.valid=false;
                        continue;
                    }
                    changes.add(new Change(i,d,"  "+fresh+" = load "+type+", ptr "+ptr+", align 1\n  "
                            +line.substring(0,at+3)+d.extend+" "+type+" "+fresh+" to "+r.group(1)));
                } else if (!d.root.equals(ptr) && w.matches() && ptr.equals(w.group(3))) {
                    String type=d.cast(w.group(1));
                    changes.add(new Change(i,d,"  "+fresh+" = trunc "+w.group(1)+" "+w.group(2)+" to "+type
                            +"\n  store "+type+" "+fresh+", ptr "+ptr+", align 1"));
                } else d.valid=false;
            }
        }
    }

    String apply(String module) {
        if (candidates.isEmpty()) return module;
        String[] lines=module.split("\n",-1);
        int start=0;
        for (int i=0;i<lines.length;i++) if (lines[i].equals("}")) {
            inspect(lines,start,i+1);
            start=i+1;
        }
        if (start<lines.length) inspect(lines,start,lines.length);
        for (Change c:changes) if (c.layout.valid && c.layout.declared) lines[c.line]=c.text;
        return String.join("\n",lines);
    }
}
