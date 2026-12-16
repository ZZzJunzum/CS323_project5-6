package impl;

import java.util.*;
import java.util.regex.*;
import static impl.IR.*;

// Compose affine updates only when signs, range and intermediate observations are preserved.
final class Recurrences {
    private final Optimizer ir;
    Recurrences(Optimizer ir) { this.ir = ir; }

    private String emitForm(List<String> out, ModularRecurrence.Plan plan,
                            Map<String,String> current, long[] coefficients,String index) {
        int count=plan.symbols().size(), mod=plan.modulus();
        long room=Long.MAX_VALUE/mod-coefficients[count];
        for (int i=0;i<count && room>=0;i++)
            room-=coefficients[i]*(plan.symbols().get(i).equals(index)?plan.limit()-1L:mod-1L);
        if (room>=0 && (mod&(mod-1))!=0) {
            long m=Long.divideUnsigned(-1L,mod)+1;
            String low=Long.toString(coefficients[count]*m);
            for (int i=0;i<count;i++) {
                if (coefficients[i]==0) continue;
                String key=plan.symbols().get(i);
                String input=ir.emit(out,"zext i32 "+current.getOrDefault(key,key)+" to i64");
                String term=ir.emit(out,"mul i64 "+input+", "+(coefficients[i]*m));
                low=low.equals("0")?term:ir.emit(out,"add i64 "+low+", "+term);
            }
            String fraction=ir.emit(out,"zext i64 "+low+" to i128");
            String product=ir.emit(out,"mul i128 "+fraction+", "+mod);
            String high=ir.emit(out,"lshr i128 "+product+", 64");
            return ir.emit(out,"trunc i128 "+high+" to i32");
        }
        String sum=Long.toString(coefficients[count]);
        long bound=coefficients[count];
        for (int i=0;i<count;i++) {
            long k=coefficients[i];
            if (k==0) continue;
            String symbol=plan.symbols().get(i);
            String value=current.getOrDefault(symbol,symbol);
            String term=ir.emit(out,"zext i32 "+value+" to i64");
            if (k!=1) term=ir.emit(out,"mul i64 "+term+", "+k);
            long upper=k*Integer.MAX_VALUE;
            if (bound>Long.MAX_VALUE-upper) {
                sum=ir.emit(out,"urem i64 "+sum+", "+mod);
                bound=mod-1;
            }
            sum=sum.equals("0") ? term : ir.emit(out,"add i64 "+sum+", "+term);
            bound+=upper;
        }
        if (bound>=mod) sum=ir.emit(out,"urem i64 "+sum+", "+mod);
        return ir.emit(out,"trunc i64 "+sum+" to i32");
    }

    private record Affine(long scale, long offset) {}
    private record StreamUpdate(String state, Affine affine, long modulus) {}

    int permutationSize(Loop l,String state) {
        StreamUpdate rule=independentUpdate(l,state);
        if (rule==null) return 0;
        long a=rule.affine.scale,b=rule.modulus;
        while (b!=0) { long r=a%b; a=b; b=r; }
        return a==1?(int)rule.modulus:0;
    }

    private StreamUpdate independentUpdate(Loop l,String requested) {
        for (String name:l.initial().keySet()) {
            if (name.equals(l.index()) || (requested!=null && !name.equals(requested))) continue;
            String seed=l.initial().get(name);
            if (seed.equals("undef")) continue;
            Map<String,Affine> values=new LinkedHashMap<>();
            values.put(name,new Affine(1,0));
            for (String line:l.instructions()) {
                int at=line.indexOf(" = ");
                if (at<0) continue;
                Matcher op=BINARY.matcher(line.substring(at+3));
                if (!op.matches()) continue;
                String dst=line.substring(0,at);
                Affine a=values.get(op.group(2));
                Integer k=constant(op.group(3));
                if (a==null && (op.group(1).equals("add") || op.group(1).equals("mul"))) {
                    a=values.get(op.group(3));
                    k=constant(op.group(2));
                }
                if (k==null || k<0 || a==null) continue;
                if (dst.equals(l.next().get(name)) && op.group(1).equals("srem") && k>1
                        && (requested!=null || (k & (k-1))!=0) && k<=(Long.MAX_VALUE/k)/k && a.scale>0
                        && a.scale*(k-1L)+a.offset<=Integer.MAX_VALUE) {
                    Integer initial=constant(seed);
                    if (initial==null || (initial>=0 && initial<k)) return new StreamUpdate(name,a,k);
                }
                Affine update=switch(op.group(1)) {
                    case "add" -> new Affine(a.scale,a.offset+k);
                    case "mul" -> k==0 ? null : new Affine(a.scale*k,a.offset*k);
                    case "shl" -> k>30 ? null : new Affine(a.scale<<k,a.offset<<k);
                    default -> null;
                };
                if (update!=null && update.scale<=Integer.MAX_VALUE && update.offset<=Integer.MAX_VALUE)
                    values.put(dst,update);
            }
        }
        return null;
    }

    private record Weight(String a,String b,String c) {}
    private record RuntimeWeights(String wide,List<Weight> lanes) {}

    private RuntimeWeights runtimeWeights(IndexedRecurrence plan,List<String> setup) {
        String d=ir.emit(setup,"zext i32 "+plan.variable()+" to i64");
        String top=ir.emit(setup,"udiv i64 -1, "+d);
        String m=ir.emit(setup,"add i64 "+top+", 1");
        String wide=ir.emit(setup,"zext i64 "+d+" to i128");
        List<Weight> weights=new ArrayList<>();
        String a="1", b="0", c="0";
        for (int j=0;j<plan.width();j++) {
            a=weightStep(setup,a,plan.a(),0,d);
            b=weightStep(setup,b,plan.a(),plan.b(),d);
            c=weightStep(setup,c,plan.a(),plan.c()+j*plan.b(),d);
            weights.add(new Weight(ir.emit(setup,"mul i64 "+a+", "+m),
                    b.equals("0")?null:ir.emit(setup,"mul i64 "+b+", "+m),
                    c.equals("0")?null:ir.emit(setup,"mul i64 "+c+", "+m)));
        }
        return new RuntimeWeights(wide,weights);
    }

    private String weightStep(List<String> setup,String value,long scale,long bias,String divisor) {
        if (value.equals("0") && bias==0) return "0";
        String product=ir.emit(setup,"mul i64 "+value+", "+scale);
        if (bias!=0) product=ir.emit(setup,"add i64 "+product+", "+bias);
        return ir.emit(setup,"urem i64 "+product+", "+divisor);
    }

    private Map<String,String> indexedLanes(Loop l,IndexedRecurrence plan,List<String> lines,
                                           Map<String,String> start,String phase,int count,Map<String,Span> bounds,
                                           RuntimeWeights weights) {
        String result=l.next().get(plan.state());
        long d=plan.modulus(), m=Long.divideUnsigned(-1L,d)+1;
        long a=1,b=0,c=0;
        String x=ir.emit(lines,"zext i32 "+start.get(plan.state())+" to i64");
        Integer fixed=constant(phase);
        String f=fixed==null?ir.emit(lines,"zext i32 "+phase+" to i64"):phase;
        Map<String,String> current=start;
        for (int j=0;j<count;j++) {
            a=a*plan.a()%d;
            b=(b*plan.a()+plan.b())%d;
            c=(c*plan.a()+plan.b()*j+plan.c())%d;
            Map<String,String> names=new LinkedHashMap<>(current);
            names.put(l.condition(),"true");
            for (String line:l.instructions()) {
                int eq=line.indexOf(" = ");
                String dst=eq<0?"":line.substring(0,eq);
                if (eq>=0) names.put(dst,ir.fresh());
                if (dst.equals(result)) {
                    long constant=fixed==null?c:(c+b*fixed)%d;
                    Weight w=weights==null?new Weight(Long.toString(a*m),
                            b!=0 && fixed==null?Long.toString(b*m):null,constant==0?null:Long.toString(constant*m))
                            :weights.lanes.get(j);
                    String low=ir.emit(lines,"mul i64 "+x+", "+w.a);
                    if (w.b!=null) {
                        String term=ir.emit(lines,"mul i64 "+f+", "+w.b);
                        low=ir.emit(lines,"add i64 "+low+", "+term);
                    }
                    if (w.c!=null) low=ir.emit(lines,"add i64 "+low+", "+w.c);
                    String wide=ir.emit(lines,"zext i64 "+low+" to i128");
                    String prod=ir.emit(lines,"mul i128 "+wide+", "+(weights==null?Long.toString(d):weights.wide));
                    String high=ir.emit(lines,"lshr i128 "+prod+", 64");
                    lines.add(names.get(dst)+" = trunc i128 "+high+" to i32");
                    bounds.put(names.get(dst),new Span(0,d-1));
                } else if (dst.equals(l.next().get(l.index()))) {
                    lines.add(names.get(dst)+" = add i32 "+start.get(l.index())+", "+(j+1));
                } else if (plan.period()!=0 && line.endsWith(" = srem i32 "+l.index()+", "+plan.period())) {
                    lines.add(names.get(dst)+" = add i32 "+phase+", "+j);
                } else lines.add(renameValues(line,names));
            }
            current=new LinkedHashMap<>();
            for (String name:l.initial().keySet()) current.put(name,renameValues(l.next().get(name),names));
        }
        return current;
    }

    private void rollResidue(Loop l,BasicBlock body,BasicBlock tail,int width,int extra,
                             String counter,Map<String,Span> bounds) {
        Integer first=constant(l.start());
        if (first==null || first<0) return;
        Map<String,Integer> shifts=new LinkedHashMap<>();
        shifts.put(counter,0);
        Map<Integer,String> residues=new LinkedHashMap<>();
        List<String> lines=new ArrayList<>();
        for (String line:body.lines) {
            int at=line.indexOf(" = ");
            if (at>0) {
                Matcher op=BINARY.matcher(line.substring(at+3));
                if (op.matches() && shifts.containsKey(op.group(2))) {
                    Integer c=constant(op.group(3));
                    int j=shifts.get(op.group(2));
                    String dst=line.substring(0,at);
                    if (op.group(1).equals("add") && c!=null && c>0 && c<width-j)
                        shifts.put(dst,j+c);
                    else if (op.group(1).equals("srem") && c!=null && c>1 && c<=Integer.MAX_VALUE-width
                            && (c&(c-1))!=0) {
                        String phase=residues.computeIfAbsent(c,k->
                            width%k==0 && extra%k==0 ? Integer.toString(first%k) : ir.fresh());
                        bounds.put(dst,new Span(0,c-1));
                        int offset=j%c;
                        if (offset==0) line=dst+" = add i32 "+phase+", 0";
                        else {
                            String diff=ir.emit(lines,"add i32 "+phase+", "+(offset-c));
                            String sign=ir.emit(lines,"ashr i32 "+diff+", 31");
                            String fix=ir.emit(lines,"and i32 "+sign+", "+c);
                            line=dst+" = add i32 "+diff+", "+fix;
                        }
                    }
                }
            }
            lines.add(line);
        }
        if (residues.isEmpty()) return;
        String branch=lines.remove(lines.size()-1);
        for (var e:residues.entrySet()) {
            int d=e.getKey();
            String phase=e.getValue();
            if (constant(phase)!=null) continue;
            bounds.put(phase,new Span(0,d-1));
            String full=phaseStep(lines,phase,width%d,d);
            String edges="[ "+first%d+", %"+l.before().name+" ], [ "+full+", %"+body.name+" ]";
            if (tail!=null) {
                String last=tail.lines.remove(tail.lines.size()-1);
                String partial=phaseStep(tail.lines,phase,(width+extra)%d,d);
                tail.lines.add(last);
                edges+=", [ "+partial+", %"+tail.name+" ]";
            }
            lines.add(0,phase+" = phi i32 "+edges);
        }
        lines.add(branch);
        body.lines=lines;
    }

    private String phaseStep(List<String> out,String phase,int k,int d) {
        if (k==0) return phase;
        String small=ir.emit(out,"icmp slt i32 "+phase+", "+(d-k));
        String plain=ir.emit(out,"add i32 "+phase+", "+k);
        String reduced=ir.emit(out,"add i32 "+phase+", "+(k-d));
        return ir.emit(out,"select i1 "+small+", i32 "+plain+", i32 "+reduced);
    }

    private void indexedStream(Map<String,BasicBlock> blocks,Loop l,BasicBlock fallback,
                               Map<String,String> fastNames,Map<String,Span> bounds,int first) {
        IndexedRecurrence plan=IndexedRecurrence.analyze(l.index(),l.initial(),l.next(),l.instructions(),first);
        if (plan==null) return;
        int width=plan.width(), p=plan.period(), tail=p%width;
        Integer end=constant(l.limit());
        int minimum=plan.variable()==null ? width : 128;
        if ((long)first+minimum>plan.cap() || end!=null && (end>plan.cap() || (long)end-first<minimum)) return;
        List<String> setup=l.before().lines;
        setup.remove(setup.size()-1);
        String enter=ir.emit(setup,"icmp sge i32 "+l.limit()+", "+(first+minimum));
        if (plan.cap()<Integer.MAX_VALUE) {
            String safe=ir.emit(setup,"icmp sle i32 "+l.limit()+", "+plan.cap());
            enter=ir.emit(setup,"and i1 "+enter+", "+safe);
        }
        String seed=l.initial().get(plan.state());
        RuntimeWeights weights=null;
        if (plan.variable()!=null) {
            String positive=ir.emit(setup,"icmp ule i32 "+plan.variable()+", "+plan.modulus());
            String small=ir.emit(setup,"icmp ult i32 "+seed+", "+plan.variable());
            String safe=ir.emit(setup,"and i1 "+small+", "+positive);
            enter=ir.emit(setup,"and i1 "+enter+", "+safe);
            BasicBlock init=new BasicBlock("p6weights"+ir.nextOptimized++);
            setup.add("br i1 "+enter+", label %"+init.name+", label %"+fallback.name);
            blocks.put(init.name,init);
            l=new Loop(init,l.head(),l.body(),l.initial(),l.next(),l.index(),l.limit());
            setup=init.lines;
            weights=runtimeWeights(plan,setup);
            enter=null;
        } else if (constant(seed)==null) {
            String small=ir.emit(setup,"icmp ult i32 "+seed+", "+plan.modulus());
            enter=ir.emit(setup,"and i1 "+enter+", "+small);
        }
        BasicBlock batch=new BasicBlock("p6indexed"+ir.nextOptimized++);
        Map<String,String> state=new LinkedHashMap<>();
        for (String key:l.initial().keySet()) state.put(key,ir.fresh());
        bounds.put(state.get(l.index()),new Span(first,plan.cap()-width));
        bounds.put(state.get(plan.state()),new Span(0,plan.modulus()-1L));
        Set<String> checks=new LinkedHashSet<>();
        Span observed=new Span(0,plan.modulus()-1L);
        Map<String,Span> ranges=ir.ranges.inductionRanges(l,checks,Map.of(plan.state(),observed,l.next().get(plan.state()),observed));
        if (checks.isEmpty() || checks.equals(Set.of(plan.state())))
            ranges.forEach((name,span)->bounds.put(state.get(name),span));
        String phase=p==0?state.get(l.index()):ir.fresh();
        Map<String,String> after=indexedLanes(l,plan,batch.lines,state,phase,width,bounds,weights);
        String nextPhase=p==0?null:ir.emit(batch.lines,"add i32 "+phase+", "+width);
        if (tail==0) {
            if (p!=0) {
                String wrap=ir.emit(batch.lines,"icmp eq i32 "+nextPhase+", "+p);
                String cycle=ir.emit(batch.lines,"select i1 "+wrap+", i32 0, i32 "+nextPhase);
                batch.lines.add(0,phase+" = phi i32 [ 0, %"+l.before().name+" ], [ "+cycle+", %"+batch.name+" ]");
            }
            finishBatch(blocks,l,fallback,fastNames,batch,enter,width,state,after);
            rollResidue(l,batch,null,width,0,state.get(l.index()),bounds);
            return;
        }
        BasicBlock edge=new BasicBlock("p6edge"+ir.nextOptimized++), rest=new BasicBlock("p6rest"+ir.nextOptimized++);
        String last=ir.emit(setup,"sub i32 "+l.limit()+", "+width);
        setup.add(enter==null ? "br label %"+batch.name : "br i1 "+enter+", label %"+batch.name+", label %"+fallback.name);
        String enough=ir.emit(batch.lines,"icmp sle i32 "+after.get(l.index())+", "+last);
        String inside=ir.emit(batch.lines,"icmp sle i32 "+nextPhase+", "+(p-width));
        String repeat=ir.emit(batch.lines,"and i1 "+enough+", "+inside);
        batch.lines.add("br i1 "+repeat+", label %"+batch.name+", label %"+edge.name);
        edge.lines.add("br i1 "+enough+", label %"+rest.name+", label %"+fallback.name);
        Map<String,String> partial=indexedLanes(l,plan,rest.lines,after,Integer.toString(p-tail),tail,bounds,weights);
        String again=ir.emit(rest.lines,"icmp sle i32 "+partial.get(l.index())+", "+last);
        rest.lines.add("br i1 "+again+", label %"+batch.name+", label %"+fallback.name);
        batch.lines.add(0,phase+" = phi i32 [ 0, %"+l.before().name+" ], [ "+nextPhase+", %"+batch.name
                +" ], [ 0, %"+rest.name+" ]");
        int pos=0;
        for (String key:l.initial().keySet()) {
            String in=", [ "+partial.get(key)+", %"+rest.name+" ]";
            batch.lines.add(pos,state.get(key)+" = phi i32 [ "+l.initial().get(key)+", %"+l.before().name
                    +" ], [ "+after.get(key)+", %"+batch.name+" ]"+in);
            if (!fallback.lines.get(pos).startsWith(fastNames.get(key)+" = phi ")) throw new IllegalStateException();
            fallback.lines.set(pos,fallback.lines.get(pos)+", [ "+after.get(key)+", %"+edge.name+" ]"+in);
            pos++;
        }
        blocks.put(batch.name,batch);
        blocks.put(edge.name,edge);
        blocks.put(rest.name,rest);
        rollResidue(l,batch,rest,width,tail,state.get(l.index()),bounds);
    }

    private void expandObservedRecurrence(Map<String,BasicBlock> blocks, Loop l, BasicBlock fallback,
                                          Map<String,String> fastNames,Map<String,Span> bounds) {
        int width=8;
        Integer first=constant(l.start());
        if (first==null || first<0 || first>Integer.MAX_VALUE-width || l.initial().size()>5 || l.instructions().size()>20) return;
        StreamUpdate update=independentUpdate(l,null);
        if (update==null) {
            indexedStream(blocks,l,fallback,fastNames,bounds,first);
            return;
        }
        String value=update.state, result=l.next().get(value);
        long d=update.modulus, multiplier=Long.divideUnsigned(-1L,d)+1;
        List<String> setup=l.before().lines;
        setup.remove(setup.size()-1);
        String enter=ir.emit(setup,"icmp sge i32 "+l.limit()+", "+(first+width));
        if (constant(l.initial().get(value))==null) {
            String safe=ir.emit(setup,"icmp ult i32 "+l.initial().get(value)+", "+d);
            enter=ir.emit(setup,"and i1 "+enter+", "+safe);
        }
        BasicBlock group=new BasicBlock("p6stream"+ir.nextOptimized++);
        Map<String,String> state=new LinkedHashMap<>();
        for (String name:l.initial().keySet()) state.put(name,ir.fresh());
        bounds.put(state.get(l.index()),new Span(first,Integer.MAX_VALUE-width));
        bounds.put(state.get(value),new Span(0,d-1));
        Set<String> checks=new LinkedHashSet<>();
        Map<String,Span> ranges=ir.ranges.inductionRanges(l,checks);
        if (checks.isEmpty() || checks.equals(Set.of(value)))
            ranges.forEach((name,span)->bounds.put(state.get(name),span));
        String x=ir.emit(group.lines,"zext i32 "+state.get(value)+" to i64");
        Map<String,String> after=new LinkedHashMap<>(state);
        long scale=1,offset=0;
        for (int lane=0;lane<width;lane++) {
            scale=(scale*update.affine.scale)%d;
            offset=(offset*update.affine.scale+update.affine.offset)%d;
            Map<String,String> names=new LinkedHashMap<>(after);
            names.put(l.condition(),"true");
            for (String line:l.instructions()) {
                int at=line.indexOf(" = ");
                String dst=at<0 ? "" : line.substring(0,at);
                if (at>=0) names.put(dst,ir.fresh());
                if (dst.equals(result)) {
                    String low=ir.emit(group.lines,"mul i64 "+x+", "+(scale*multiplier));
                    if (offset!=0) low=ir.emit(group.lines,"add i64 "+low+", "+(offset*multiplier));
                    String fraction=ir.emit(group.lines,"zext i64 "+low+" to i128");
                    String prod=ir.emit(group.lines,"mul i128 "+fraction+", "+d);
                    String high=ir.emit(group.lines,"lshr i128 "+prod+", 64");
                    group.lines.add(names.get(dst)+" = trunc i128 "+high+" to i32");
                    bounds.put(names.get(dst),new Span(0,d-1));
                } else if (at>=0 && line.startsWith(dst+" = srem i32 "+result+", ")) {
                    Integer m=constant(line.substring(line.lastIndexOf(' ')+1));
                    if (m!=null && m>0 && (m & (m-1))==0)
                        group.lines.add(names.get(dst)+" = and i32 "+names.get(result)+", "+(m-1));
                    else group.lines.add(renameValues(line,names));
                } else group.lines.add(renameValues(line,names));
            }
            after=new LinkedHashMap<>();
            for (String name:l.initial().keySet()) after.put(name,renameValues(l.next().get(name),names));
        }
        finishBatch(blocks,l,fallback,fastNames,group,enter,width,state,after);
        rollResidue(l,group,null,width,0,state.get(l.index()),bounds);
    }

    private record Accumulation(String state,String sum,String result,String term,int modulus,int multiplier) {}

    static int inputScale(Matcher op,String state) {
        if (!op.matches()) return 0;
        boolean left=state.equals(op.group(2));
        if (!left && !state.equals(op.group(3))) return 0;
        Integer n=constant(op.group(left?3:2));
        if (n==null) return 0;
        if (op.group(1).equals("mul")) return n;
        return left && op.group(1).equals("shl") && n>=0 && n<=30?1<<n:0;
    }

    private Accumulation reduction(Loop l) {
        if (l.initial().size()!=2 || l.instructions().size()>24) return null;
        String state=null;
        for (String name:l.initial().keySet()) if (!name.equals(l.index())) state=name;
        if (state==null || l.initial().get(state).equals("undef")) return null;
        Map<String,String> defs=new LinkedHashMap<>();
        Map<String,Integer> uses=new LinkedHashMap<>();
        boolean load=false;
        for (String line:l.instructions()) {
            int eq=line.indexOf(" = ");
            if (eq<0) return null;
            String rhs=line.substring(eq+3);
            if (READ32.matcher(line).matches()) load=true;
            else if (!safeArithmetic(rhs)) return null;
            defs.put(line.substring(0,eq),rhs);
            Matcher m=REGISTER.matcher(rhs);
            while (m.find()) uses.merge(m.group(),1,Integer::sum);
        }
        String result=l.next().get(state);
        if (!load || uses.containsKey(result) || uses.getOrDefault(state,0)!=1) return null;
        Matcher rem=BINARY.matcher(defs.getOrDefault(result,""));
        if (!rem.matches() || !rem.group(1).equals("srem")) return null;
        String sum=rem.group(2);
        Integer d=constant(rem.group(3));
        if (d==null || d<=1 || uses.getOrDefault(sum,0)!=1) return null;
        Matcher addition=BINARY.matcher(defs.getOrDefault(sum,""));
        if (!addition.matches() || !addition.group(1).equals("add")) return null;
        String term=addition.group(2).equals(state)?addition.group(3):
                addition.group(3).equals(state)?addition.group(2):null;
        if (term!=null) return defs.containsKey(term)?new Accumulation(state,sum,result,term,d,1):null;
        for (int j=2;j<=3;j++) {
            String product=addition.group(j),input=addition.group(5-j);
            if (uses.getOrDefault(product,0)!=1 || !defs.containsKey(input)) continue;
            int scale=inputScale(BINARY.matcher(defs.getOrDefault(product,"")),state);
            if (scale>=2 && (long)scale*(d-1)<Integer.MAX_VALUE)
                return new Accumulation(state,sum,result,input,d,scale);
        }
        return null;
    }

    boolean shortReduction(Map<String,BasicBlock> blocks,Loop l,int trips,int step,String exit,
                           Map<String,Span> loads,Map<String,Span> bounds) {
        Accumulation a=reduction(l);
        if (a==null || !terminator(l.before()).equals("br label %"+l.head().name)) return false;
        long end=(long)constant(l.start())+(long)trips*step;
        String seed=l.initial().get(a.state), product=null;
        if (a.multiplier!=1) for (String line:l.instructions()) {
            if (!line.startsWith(a.sum+" = ")) continue;
            Matcher sum=BINARY.matcher(line.substring(a.sum.length()+3));
            if (!sum.matches()) return false;
            product=sum.group(sum.group(2).equals(a.term)?3:2);
        }
        if (a.multiplier!=1 && product==null) return false;
        int split=0;
        long[] powers=new long[trips+1];
        long weight=1,sum=0;
        for (int i=trips;i>=0;i--) {
            powers[i]=weight;
            sum+=weight;
            weight=weight*a.multiplier%a.modulus;
        }
        long cap=Math.min(Integer.MAX_VALUE/(1L+a.multiplier),
                Integer.MAX_VALUE-(a.modulus-1L)*a.multiplier);
        cap=Math.min(cap,Integer.MAX_VALUE/sum);
        if (cap<1) return false;
        List<String> source=new ArrayList<>(),slow=new ArrayList<>();
        Map<String,String> scalar=new LinkedHashMap<>(l.initial());
        scalar.put(l.condition(),"true");
        List<String> terms=new ArrayList<>(List.of(seed));
        Map<String,String> names=new LinkedHashMap<>(l.initial());
        names.put(l.condition(),"true");
        for (int i=0;i<trips;i++) {
            names.put(l.index(),Long.toString(constant(l.start())+(long)i*step));
            scalar.put(l.index(),names.get(l.index()));
            for (String line:l.instructions()) {
                int at=line.indexOf(" = ");
                String name=line.substring(0,at);
                boolean delayed=name.equals(product) || name.equals(a.sum) || name.equals(a.result);
                String temp=ir.emit(slow,renameValues(line.substring(at+3),scalar));
                if (loads.containsKey(name)) bounds.put(temp,loads.get(name));
                scalar.put(name,temp);
                if (delayed) continue;
                String value=ir.emit(source,renameValues(line.substring(at+3),names));
                if (loads.containsKey(name)) bounds.put(value,loads.get(name));
                if (name.equals(a.term)) terms.add(value);
                names.put(name,value);
            }
            if (i==0) split=source.size();
            scalar.put(a.state,scalar.get(a.result));
        }
        if (terms.size()!=trips+1) throw new IllegalStateException("unmatched private term");
        String mask=reducePairs(source,"or i32",terms);
        String ok=ir.emit(source,"icmp ule i32 "+mask+", "+cap);
        BasicBlock fast=new BasicBlock("p6weighted"+ir.nextOptimized++);
        List<String> pieces=new ArrayList<>(),lines=fast.lines;
        for (int i=0;i<terms.size();i++) {
            if (powers[i]==0) continue;
            String t=terms.get(i);
            pieces.add(powers[i]==1?t:ir.emit(lines,"mul i32 "+t+", "+powers[i]));
        }
        String total=reducePairs(lines,"add i32",pieces);
        if (pieces.size()>1) bounds.put(total,new Span(0,sum*cap));
        String answer=ir.emit(lines,"srem i32 "+total+", "+a.modulus);
        source.add("br i1 "+ok+", label %"+fast.name+", label %"+l.body().name);
        l.before().lines.remove(l.before().lines.size()-1);
        BasicBlock check=new BasicBlock("p6more"+ir.nextOptimized++);
        l.before().lines.addAll(source.subList(0,split));
        String first=ir.emit(l.before().lines,"icmp ule i32 "+terms.get(1)+", "+cap);
        l.before().lines.add("br i1 "+first+", label %"+check.name+", label %"+l.body().name);
        check.lines.addAll(source.subList(split,source.size()));
        blocks.put(check.name,check);
        lines.add("br label %"+l.head().name);
        slow.add("br label %"+l.head().name);
        l.body().lines=slow;
        String compare=l.head().lines.get(l.head().lines.size()-2);
        l.head().lines=new ArrayList<>(List.of(
                a.state+" = phi i32 [ "+answer+", %"+fast.name+" ], [ "+scalar.get(a.state)+", %"+l.body().name+" ]",
                l.index()+" = add i32 "+end+", 0",compare,"br label %"+exit));
        blocks.put(fast.name,fast);
        return true;
    }

    private boolean vectorTerms(Loop l,Accumulation a,String iv,int width,boolean reverse,List<String> setup,
                                List<String> code,List<String> terms) {
        BasicBlock reduced=new BasicBlock(l.body().name);
        for (String line:l.body().lines)
            if (!line.startsWith(a.sum+" = ") && !line.startsWith(a.result+" = ")) reduced.lines.add(line);
        Vectorizer.VectorPack pack=ir.vectors.new VectorPack(new Loop(l.before(),l.head(),reduced,l.initial(),l.next(),l.index(),l.limit()));
        pack.reverse=reverse;
        String first=reverse?ir.emit(pack.lines,"sub i32 "+iv+", 3"):iv;
        for (int i=0;i<width;i+=4) {
            if (!pack.emitPack(first,i,Map.of(),true) || !pack.values.containsKey(a.term)) return false;
            terms.add(pack.values.get(a.term));
        }
        setup.addAll(pack.setup);
        code.addAll(pack.lines);
        return true;
    }

    private boolean scalarTerms(BasicBlock unrolled,Accumulation a,Map<String,String> fastNames,
                                String index,String iv,int width,List<String> code,List<String> terms) {
        Map<String,String> renames=new LinkedHashMap<>();
        renames.put(fastNames.get(index),iv);
        String carried=fastNames.get(a.state), partial=null, scaled=null;
        for (String line:unrolled.lines.subList(0,unrolled.lines.size()-1)) {
            int eq=line.indexOf(" = ");
            if (eq<0) return false;
            String dest=line.substring(0,eq), rhs=line.substring(eq+3);
            Matcher op=BINARY.matcher(rhs);
            String previous=a.multiplier==1?carried:scaled;
            if (a.multiplier!=1 && inputScale(op,carried)==a.multiplier) {
                scaled=dest;
            } else if (op.matches() && op.group(1).equals("add")
                    && (op.group(2).equals(previous) || op.group(3).equals(previous))) {
                String term=op.group(op.group(2).equals(previous)?3:2);
                terms.add(renameValues(term,renames));
                partial=dest;
                scaled=null;
            } else if (op.matches() && op.group(1).equals("srem") && op.group(2).equals(partial)) {
                carried=dest;
                partial=null;
            } else {
                renames.put(dest,ir.fresh());
                code.add(renameValues(line,renames));
            }
        }
        return terms.size()==width && partial==null && scaled==null;
    }

    String reducePairs(List<String> code,String op,List<String> terms) {
        while (terms.size()>1) {
            List<String> combined=new ArrayList<>();
            for (int i=0;i<terms.size();i+=2)
                combined.add(i+1==terms.size()?terms.get(i):ir.emit(code,op+" "+terms.get(i)+", "+terms.get(i+1)));
            terms=combined;
        }
        return terms.get(0);
    }

    private record WeightedResult(String valid,String value) {}

    private WeightedResult weightedReduction(List<String> code,Accumulation a,String carry,
                                              List<String> terms,String mask) {
        long d=a.modulus, power=1, sum=0;
        long[] weights=new long[terms.size()];
        for (int i=weights.length-1;i>=0;i--) {
            weights[i]=power;
            sum+=power;
            power=power*a.multiplier%d;
        }
        long cap=Integer.MAX_VALUE-(d-1)*a.multiplier;
        long initial=power*(d-1);
        long direct=(Long.MAX_VALUE/d-initial)/sum;
        boolean magic=(d&(d-1))!=0 && direct>=Math.min(cap,1048576L);
        cap=Math.min(cap,magic?direct:(Long.MAX_VALUE-initial)/sum);
        String ok=ir.emit(code,"icmp ule i32 "+mask+", "+cap);
        long scale=magic?Long.divideUnsigned(-1L,d)+1:1;
        List<String> parts=new ArrayList<>();
        for (int i=0;i<weights.length;i++) {
            long weight=weights[i]*scale;
            if (weight==0) {
                parts.add("0");
                continue;
            }
            String v=ir.emit(code,"zext i32 "+terms.get(i)+" to i64");
            parts.add(weight==1?v:ir.emit(code,"mul i64 "+v+", "+weight));
        }
        String total=reducePairs(code,"add i64",parts);
        if (power!=0) {
            String seed=ir.emit(code,"zext i32 "+carry+" to i64");
            if (power*scale!=1) seed=ir.emit(code,"mul i64 "+seed+", "+(power*scale));
            total=ir.emit(code,"add i64 "+seed+", "+total);
        }
        String value;
        if (magic) {
            String wide=ir.emit(code,"zext i64 "+total+" to i128");
            String p=ir.emit(code,"mul i128 "+wide+", "+d);
            String r=ir.emit(code,"lshr i128 "+p+", 64");
            value=ir.emit(code,"trunc i128 "+r+" to i32");
        } else {
            String r=ir.emit(code,"urem i64 "+total+", "+d);
            value=ir.emit(code,"trunc i64 "+r+" to i32");
        }
        return new WeightedResult(ok,value);
    }

    boolean deferRemainder(Map<String,BasicBlock> blocks, Loop l, BasicBlock fallback,
                                    BasicBlock unrolled,int factor, Map<String,String> fastNames,
                                    boolean reverse,boolean inclusive) {
        Accumulation a=reduction(l);
        Integer start=constant(l.start()), end=constant(l.limit());
        if (a==null || l.start().equals("undef") || l.limit().equals("undef")) return false;
        if (reverse) {
            if (end==null || end<0 || end>Integer.MAX_VALUE-32) return false;
        } else if (inclusive || (start!=null && (start<0 || start>Integer.MAX_VALUE-32))) return false;
        String seed=l.initial().get(a.state);
        Integer base=constant(seed);
        if (base!=null && (base<0 || base>=a.modulus)) return false;
        Map<String,String> state=new LinkedHashMap<>();
        for (String name:l.initial().keySet()) state.put(name,ir.fresh());
        String iv=state.get(l.index()), carry=state.get(a.state);
        BasicBlock group=new BasicBlock("p6sum"+ir.nextOptimized++);
        List<String> setup=new ArrayList<>(), code=group.lines, terms=new ArrayList<>();
        int width=32;
        boolean vector=a.multiplier==1 && vectorTerms(l,a,iv,width,reverse,setup,code,terms);
        if (!vector) {
            width=factor;
            terms.clear();
            if (!scalarTerms(unrolled,a,fastNames,l.index(),iv,width,code,terms)) return false;
        }
        int distance=width-(inclusive?1:0);
        if (start!=null && end!=null && (reverse?(long)start-end:(long)end-start)<distance) return false;
        String type=vector?V4:"i32";
        String ok,result;
        if (a.multiplier==1) {
            String total=reducePairs(code,"add "+type,terms);
            String mask=reducePairs(code,"or "+type,terms);
            if (vector) {
                total=ir.vectors.horizontal(code,"add",total);
                mask=ir.vectors.horizontal(code,"or",mask);
            }
            long cap=(Integer.MAX_VALUE+1L-a.modulus)/width;
            ok=ir.emit(code,"icmp ule i32 "+mask+", "+cap);
            total=ir.emit(code,"add i32 "+carry+", "+total);
            result=ir.emit(code,"srem i32 "+total+", "+a.modulus);
        } else {
            WeightedResult rolled=weightedReduction(code,a,carry,terms,reducePairs(code,"or i32",terms));
            ok=rolled.valid;
            result=rolled.value;
        }
        String next=ir.emit(code,"add i32 "+iv+", "+(reverse?-width:width));
        String accepted=ir.emit(code,"select i1 "+ok+", i32 "+result+", i32 "+carry);
        String consumed=ir.emit(code,"select i1 "+ok+", i32 "+next+", i32 "+iv);
        String enough,more;
        if (reverse) {
            enough=ir.emit(setup,"icmp sge i32 "+l.start()+", "+(end+distance));
            more=ir.emit(code,"icmp sge i32 "+next+", "+(end+distance));
        } else {
            String limit=ir.emit(setup,"sub i32 "+l.limit()+", "+distance);
            if (start!=null) enough=ir.emit(setup,"icmp sge i32 "+l.limit()+", "+(start+distance));
            else {
                String wide=ir.emit(setup,"icmp sge i32 "+l.limit()+", "+distance);
                String safe=ir.emit(setup,"icmp ule i32 "+l.start()+", "+limit);
                enough=ir.emit(setup,"and i1 "+wide+", "+safe);
            }
            more=ir.emit(code,"icmp sle i32 "+next+", "+limit);
        }
        if (base==null) {
            String valid=ir.emit(setup,"icmp ult i32 "+seed+", "+a.modulus);
            enough=ir.emit(setup,"and i1 "+enough+", "+valid);
        }
        String repeat=ir.emit(code,"and i1 "+ok+", "+more);
        code.add("br i1 "+repeat+", label %"+group.name+", label %"+fallback.name);
        int pos=0;
        for (String name:l.initial().keySet()) {
            boolean counter=name.equals(l.index());
            String in=counter?next:result, out=counter?consumed:accepted;
            code.add(pos,state.get(name)+" = phi i32 [ "+l.initial().get(name)+", %"+l.before().name+" ], [ "+in+", %"+group.name+" ]");
            if (!fallback.lines.get(pos).startsWith(fastNames.get(name)+" = phi ")) throw new IllegalStateException();
            fallback.lines.set(pos,fallback.lines.get(pos)+", [ "+out+", %"+group.name+" ]");
            pos++;
        }
        l.before().lines.remove(l.before().lines.size()-1);
        l.before().lines.addAll(setup);
        l.before().lines.add("br i1 "+enough+", label %"+group.name+", label %"+fallback.name);
        blocks.put(group.name,group);
        return true;
    }

    private String applyAffine(BasicBlock block,String x,String a,String b,String mod,boolean narrow,
                               Map<String,Span> bounds) {
        List<String> lines=block.lines;
        if (mod==null || narrow) {
            String product=ir.emit(lines,"mul i32 "+x+", "+a);
            String sum=ir.emit(lines,"add i32 "+product+", "+b);
            if (mod==null) return sum;
            long d=constant(mod);
            bounds.put(sum,new Span(0,d*(d-1)));
            return ir.emit(lines,"srem i32 "+sum+", "+mod);
        }
        String wx=ir.emit(lines,"zext i32 "+x+" to i64");
        String wa=ir.emit(lines,"zext i32 "+a+" to i64");
        String wb=ir.emit(lines,"zext i32 "+b+" to i64");
        String wd=ir.emit(lines,"zext i32 "+mod+" to i64");
        String product=ir.emit(lines,"mul i64 "+wx+", "+wa);
        String sum=ir.emit(lines,"add i64 "+product+", "+wb);
        String rem=ir.emit(lines,"urem i64 "+sum+", "+wd);
        return ir.emit(lines,"trunc i64 "+rem+" to i32");
    }

    private boolean composePowers(Map<String,BasicBlock> blocks, Loop l,BasicBlock fallback,Map<String,Span> bounds) {
        AffinePower plan=AffinePower.match(l.index(),l.initial(),l.next(),l.instructions());
        Integer start=constant(l.start()), end=constant(l.limit());
        if (plan==null || start==null || start<0 || start>Integer.MAX_VALUE-16 || (end!=null && end<start+16)) return false;
        String a=plan.multiplier(), b=plan.offset(), s=l.initial().get(plan.key()), mod=plan.modulus();
        Integer d=mod==null?null:constant(mod);
        if (d!=null && d<=1) return false;
        boolean narrow=d!=null && d<=46340;
        List<String> pre=new ArrayList<>();
        String valid=ir.emit(pre,"icmp sge i32 "+l.limit()+", "+(start+16));
        if (mod!=null) {
            String positive=ir.emit(pre,"icmp sgt i32 "+mod+", 1");
            valid=ir.emit(pre,"and i1 "+valid+", "+positive);
            for (String val:List.of(a,b,s)) {
                String test=ir.emit(pre,(narrow || val.equals(s))?"icmp ult i32 "+val+", "+mod:"icmp sge i32 "+val+", 0");
                valid=ir.emit(pre,"and i1 "+valid+", "+test);
            }
            if (!narrow) {
                String wa=ir.emit(pre,"zext i32 "+a+" to i64");
                String wb=ir.emit(pre,"zext i32 "+b+" to i64");
                String wd=ir.emit(pre,"zext i32 "+mod+" to i64");
                String max=ir.emit(pre,"sub i64 "+wd+", 1");
                String top=ir.emit(pre,"mul i64 "+wa+", "+max);
                String worst=ir.emit(pre,"add i64 "+top+", "+wb);
                String fits=ir.emit(pre,"icmp ule i64 "+worst+", "+Integer.MAX_VALUE);
                valid=ir.emit(pre,"and i1 "+valid+", "+fits);
            }
        }
        BasicBlock power=new BasicBlock("p6pow"+ir.nextOptimized++);
        String answer=s;
        if (end!=null && end-start<=128) {
            String scale=a, bias=b;
            for (int n=end-start;n>0;n>>>=1) {
                if ((n&1)!=0) answer=applyAffine(power,answer,scale,bias,mod,narrow,bounds);
                if (n>1) {
                    bias=applyAffine(power,bias,scale,bias,mod,narrow,bounds);
                    scale=applyAffine(power,scale,scale,"0",mod,narrow,bounds);
                }
            }
            power.lines.add("br label %"+l.head().name);
        } else {
            String length=ir.emit(pre,"sub i32 "+l.limit()+", "+start);
            answer=repeatAffine(power,l.before(),l.head(),length,s,a,b,mod,narrow,bounds);
        }
        l.before().lines.remove(l.before().lines.size()-1);
        l.before().lines.addAll(pre);
        l.before().lines.add("br i1 "+valid+", label %"+power.name+", label %"+fallback.name);
        for (int i=0;i<l.initial().size();i++) {
            String line=l.head().lines.get(i);
            String value=line.startsWith(l.index()+" = ")?l.limit():answer;
            l.head().lines.set(i,line+", [ "+value+", %"+power.name+" ]");
        }
        blocks.put(power.name,power);
        return true;
    }

    String repeatPeriodic(BasicBlock power,BasicBlock from,BasicBlock to,String times,
                          String seed,String a,String b,String modulus) {
        return repeatAffine(power,from,to,times,seed,a,b,modulus,false,Map.of());
    }

    private String repeatAffine(BasicBlock power,BasicBlock from,BasicBlock to,String length,
                                String s,String a,String b,String mod,boolean narrow,Map<String,Span> bounds) {
        String count=ir.fresh(),state=ir.fresh(),scale=ir.fresh(),bias=ir.fresh();
        String proposal=applyAffine(power,state,scale,bias,mod,narrow,bounds);
        String low=ir.emit(power.lines,"and i32 "+count+", 1");
        String take=ir.emit(power.lines,"icmp ne i32 "+low+", 0");
        String answer=ir.emit(power.lines,"select i1 "+take+", i32 "+proposal+", i32 "+state);
        String nextScale=applyAffine(power,scale,scale,"0",mod,narrow,bounds);
        String nextBias=applyAffine(power,bias,scale,bias,mod,narrow,bounds);
        String half=ir.emit(power.lines,"lshr i32 "+count+", 1");
        String more=ir.emit(power.lines,"icmp ne i32 "+half+", 0");
        power.lines.add("br i1 "+more+", label %"+power.name+", label %"+to.name);
        List<String> dest=List.of(count,state,scale,bias), seed=List.of(length,s,a,b), next=List.of(half,answer,nextScale,nextBias);
        for (int i=0;i<dest.size();i++)
            power.lines.add(i,dest.get(i)+" = phi i32 [ "+seed.get(i)+", %"+from.name+" ], [ "+next.get(i)+", %"+power.name+" ]");
        return answer;
    }

    void reverseModulo(Map<String,BasicBlock> blocks,Loop l,BasicBlock fallback) {
        Integer end=constant(l.limit());
        if (end==null || end<0) return;
        ModularRecurrence.Plan plan=ModularRecurrence.analyze(l.index(),l.initial(),l.next(),l.instructions(),true);
        if (plan==null || (long)end+plan.width()+1>=plan.limit()) return;
        Integer first=constant(l.start());
        if (first!=null && (first<=end+plan.width() || first>=plan.limit())) return;
        BasicBlock peel=new BasicBlock("p6down"+ir.nextOptimized++), batch=new BasicBlock("p6down"+ir.nextOptimized++);
        List<String> setup=l.before().lines;
        setup.remove(setup.size()-1);
        String enough=ir.emit(setup,"icmp sgt i32 "+l.start()+", "+(end+plan.width()));
        String cap=ir.emit(setup,"icmp slt i32 "+l.start()+", "+plan.limit());
        String enter=ir.emit(setup,"and i1 "+enough+", "+cap);
        setup.add("br i1 "+enter+", label %"+peel.name+", label %"+fallback.name);
        Map<String,String> names=new LinkedHashMap<>(l.initial());
        for (String line:l.instructions()) {
            names.put(line.substring(0,line.indexOf(" = ")),ir.fresh());
            peel.lines.add(renameValues(line,names));
        }
        Map<String,String> state=new LinkedHashMap<>(), after=new LinkedHashMap<>();
        Set<String> guarded=new LinkedHashSet<>(plan.guarded());
        for (String key:l.initial().keySet()) {
            state.put(key,ir.fresh());
            if (!key.equals(l.index())) guarded.add(names.get(l.next().get(key)));
        }
        String valid=null;
        for (String value:guarded) {
            String small=ir.emit(peel.lines,"icmp ult i32 "+value+", "+plan.modulus());
            valid=valid==null?small:ir.emit(peel.lines,"and i1 "+valid+", "+small);
        }
        peel.lines.add("br i1 "+valid+", label %"+batch.name+", label %"+fallback.name);
        for (var output:plan.outputs().entrySet())
            after.put(output.getKey(),emitForm(batch.lines,plan,state,output.getValue(),l.index()));
        String next=ir.emit(batch.lines,"sub i32 "+state.get(l.index())+", "+plan.width());
        after.put(l.index(),next);
        String more=ir.emit(batch.lines,"icmp sge i32 "+next+", "+(end+plan.width()));
        batch.lines.add("br i1 "+more+", label %"+batch.name+", label %"+fallback.name);
        int pos=0;
        for (String key:l.initial().keySet()) {
            String edges="[ "+names.get(l.next().get(key))+", %"+peel.name+" ], [ "+after.get(key)+", %"+batch.name+" ]";
            batch.lines.add(pos,state.get(key)+" = phi i32 "+edges);
            fallback.lines.set(pos,fallback.lines.get(pos)+", "+edges);
            pos++;
        }
        blocks.put(peel.name,peel);
        blocks.put(batch.name,batch);
        widenTransfer(blocks,l,plan,peel,batch,true);
    }

    void combineModularSteps(Map<String,BasicBlock> blocks, Loop l, BasicBlock fallback,
                                     Map<String,String> fastNames,Map<String,Span> bounds) {
        ModularRecurrence.Plan plan=ModularRecurrence.analyze(l.index(),l.initial(),l.next(),l.instructions());
        if (plan==null) {
            if (composePowers(blocks,l,fallback,bounds)) return;
            expandObservedRecurrence(blocks,l,fallback,fastNames,bounds);
            return;
        }
        Integer end=constant(l.limit());
        int start=constant(l.start());
        if (end!=null && (end>plan.limit() || (long)end-start<plan.width())) return;
        boolean dynamic=false;
        for (String value:l.initial().values()) if (constant(value)==null) dynamic=true;
        if (dynamic && (long)start+plan.width()<plan.limit()
                && (end==null || (long)end-start>plan.width())) {
            BasicBlock peeled=new BasicBlock("p6first"+ir.nextOptimized++);
            Map<String,String> names=new LinkedHashMap<>(l.initial());
            for (String line:l.instructions()) {
                String dst=line.substring(0,line.indexOf(" = "));
                names.put(dst,ir.fresh());
                peeled.lines.add(renameValues(line,names));
            }
            Map<String,String> seeded=new LinkedHashMap<>();
            for (String name:l.initial().keySet())
                seeded.put(name,name.equals(l.index()) ? Integer.toString(start+1) : names.get(l.next().get(name)));
            ModularRecurrence.Plan shifted=ModularRecurrence.analyze(l.index(),seeded,l.next(),l.instructions());
            if (shifted!=null) {
                List<String> before=l.before().lines;
                before.remove(before.size()-1);
                String enough=ir.emit(before,"icmp sge i32 "+l.limit()+", "+(start+1+plan.width()));
                before.add("br i1 "+enough+", label %"+peeled.name+", label %"+fallback.name);
                int pos=0;
                for (String value:seeded.values()) {
                    fallback.lines.set(pos,fallback.lines.get(pos)+", [ "+value+", %"+peeled.name+" ]");
                    pos++;
                }
                peeled.lines.add("br label %"+fallback.name);
                blocks.put(peeled.name,peeled);
                l=new Loop(peeled,l.head(),l.body(),seeded,l.next(),l.index(),l.limit());
                start++;
                plan=shifted;
            }
        }
        List<String> setup=l.before().lines;
        setup.remove(setup.size()-1);
        String enter=ir.emit(setup,"icmp sge i32 "+l.limit()+", "+(start+plan.width()));
        if (plan.limit()<Integer.MAX_VALUE) {
            String safe=ir.emit(setup,"icmp sle i32 "+l.limit()+", "+plan.limit());
            enter=ir.emit(setup,"and i1 "+enter+", "+safe);
        }
        for (String external:plan.guarded()) {
            String small=ir.emit(setup,"icmp ult i32 "+external+", "+plan.modulus());
            enter=ir.emit(setup,"and i1 "+enter+", "+small);
        }
        BasicBlock batch=new BasicBlock("p6mod"+ir.nextOptimized++);
        Map<String,String> state=new LinkedHashMap<>(), after=new LinkedHashMap<>();
        for (String name:l.initial().keySet()) state.put(name,ir.fresh());
        for (var output:plan.outputs().entrySet())
            after.put(output.getKey(),emitForm(batch.lines,plan,state,output.getValue(),l.index()));
        String next=ir.emit(batch.lines,"add i32 "+state.get(l.index())+", "+plan.width());
        after.put(l.index(),next);
        finishBatch(blocks,l,fallback,fastNames,batch,enter,plan.width(),state,after);
        widenTransfer(blocks,l,plan,l.before(),batch,false);
    }

    private void widenTransfer(Map<String,BasicBlock> blocks,Loop l,ModularRecurrence.Plan plan,
                               BasicBlock from,BasicBlock batch,boolean reverse) {
        int origin=constant(reverse?l.limit():l.start());
        Integer stop=constant(reverse?l.start():l.limit());
        long extent=257L*plan.width();
        if (origin+extent>=plan.limit() || (stop!=null && (long)stop-origin<extent)) return;
        ModularRecurrence.Plan wide=plan;
        for (int i=0;i<8;i++) wide=wide.doubled(l.index(),reverse);
        BasicBlock gate=new BasicBlock("p6route"+ir.nextOptimized++), loop=new BasicBlock("p6wide"+ir.nextOptimized++);
        Map<String,String> seeds=new LinkedHashMap<>(), state=new LinkedHashMap<>(), next=new LinkedHashMap<>();
        int pos=0;
        for (String name:l.initial().keySet()) {
            seeds.put(name,edgeValue(batch.lines.get(pos++),from.name));
            state.put(name,ir.fresh());
        }
        String limit=reverse?Long.toString(origin+extent):ir.emit(gate.lines,"sub i32 "+l.limit()+", "+extent);
        String test=reverse?"icmp sge i32 ":"icmp sle i32 ";
        String enter=ir.emit(gate.lines,test+seeds.get(l.index())+", "+limit);
        String edge=", label %"+loop.name+", label %"+batch.name;
        gate.lines.add("br i1 "+enter+edge);
        for (var row:wide.outputs().entrySet())
            next.put(row.getKey(),emitForm(loop.lines,wide,state,row.getValue(),l.index()));
        String iv=ir.emit(loop.lines,(reverse?"sub":"add")+" i32 "+state.get(l.index())+", "+wide.width());
        next.put(l.index(),iv);
        String again=ir.emit(loop.lines,test+iv+", "+limit);
        loop.lines.add("br i1 "+again+edge);
        pos=0;
        for (String name:l.initial().keySet()) {
            String back=", [ "+next.get(name)+", %"+loop.name+" ]";
            loop.lines.add(pos,state.get(name)+" = phi i32 [ "+seeds.get(name)+", %"+gate.name+" ]"+back);
            String old=batch.lines.get(pos);
            batch.lines.set(pos,old.replace(", %"+from.name+" ]",", %"+gate.name+" ]")+back);
            pos++;
        }
        from.lines.set(from.lines.size()-1,renameValues(terminator(from),Map.of("%"+batch.name,"%"+gate.name)));
        blocks.put(gate.name,gate);
        blocks.put(loop.name,loop);
    }

    private void finishBatch(Map<String,BasicBlock> blocks, Loop l, BasicBlock fallback, Map<String,String> fastNames,
                             BasicBlock batch, String enter, int width, Map<String,String> state, Map<String,String> after) {
        List<String> setup=l.before().lines;
        String last=ir.emit(setup,"sub i32 "+l.limit()+", "+width);
        setup.add(enter==null ? "br label %"+batch.name : "br i1 "+enter+", label %"+batch.name+", label %"+fallback.name);
        String next=after.get(l.index());
        String repeat=ir.emit(batch.lines,"icmp sle i32 "+next+", "+last);
        batch.lines.add("br i1 "+repeat+", label %"+batch.name+", label %"+fallback.name);
        int pos=0;
        for (String name:l.initial().keySet()) {
            String incoming=", [ "+after.get(name)+", %"+batch.name+" ]";
            batch.lines.add(pos,state.get(name)+" = phi i32 [ "+l.initial().get(name)+", %"+l.before().name+" ]"+incoming);
            String original=fallback.lines.get(pos);
            if (!original.startsWith(fastNames.get(name)+" = phi ")) throw new IllegalStateException();
            fallback.lines.set(pos,original+incoming);
            pos++;
        }
        blocks.put(batch.name,batch);
    }

}

record AffinePower(String key,String multiplier,String offset,String modulus) {
    static AffinePower match(String index, Map<String,String> initial, Map<String,String> next,List<String> lines) {
        if (initial.size()!=2 || lines.size()>5) return null;
        String key=null;
        for (String name:initial.keySet()) if (!name.equals(index)) key=name;
        if (key==null || initial.get(key).equals("undef")) return null;
        Map<String,String[]> defs=new HashMap<>();
        for (String line:lines) {
            int eq=line.indexOf(" = ");
            if (eq<0) return null;
            String name=line.substring(0,eq);
            Matcher m=IR.BINARY.matcher(line.substring(eq+3));
            if (!m.matches()) return null;
            String op=m.group(1);
            if (op.equals("sdiv") || (op.equals("srem") && !name.equals(next.get(key)))) return null;
            defs.put(name,new String[]{op,m.group(2),m.group(3)});
        }
        String at=next.get(key),mod=null,scale="1",bias="0";
        String[] expr=defs.get(at);
        if (expr==null) return null;
        if (expr[0].equals("srem")) {
            mod=expr[2];
            if (!invariant(mod,defs,initial)) return null;
            at=expr[1];
            expr=defs.get(at);
        }
        if (expr!=null && expr[0].equals("add")) {
            int i=invariant(expr[2],defs,initial)?2:1;
            bias=expr[i];
            at=expr[3-i];
            expr=defs.get(at);
        }
        if (expr!=null && expr[0].equals("mul")) {
            int i=expr[1].equals(key)?1:2;
            at=expr[i];
            scale=expr[3-i];
        } else if (expr!=null && expr[0].equals("shl")) {
            Integer k=IR.constant(expr[2]);
            if (k==null || k<0 || k>30) return null;
            at=expr[1];
            scale=Integer.toString(1<<k);
        }
        if (!at.equals(key) || !invariant(scale,defs,initial) || !invariant(bias,defs,initial)) return null;
        return new AffinePower(key,scale,bias,mod);
    }

    private static boolean invariant(String v,Map<String,String[]> defs,Map<String,String> initial) {
        return !v.equals("undef") && !defs.containsKey(v) && !initial.containsKey(v);
    }
}

final class ModularRecurrence {
    record Plan(int modulus, int width, int limit, List<String> symbols,
                Set<String> guarded, Map<String,long[]> outputs) {
        Plan doubled(String index,boolean reverse) {
            Map<String,long[]> squared=new LinkedHashMap<>();
            int n=symbols.size();
            long shift=(reverse?modulus-width%modulus:width%modulus);
            for (var output:outputs.entrySet()) {
                long[] a=output.getValue(), row=new long[n+1];
                row[n]=a[n];
                for (int i=0;i<n;i++) {
                    if (a[i]==0) continue;
                    String symbol=symbols.get(i);
                    long[] b=outputs.get(symbol);
                    if (b==null) {
                        row[i]=(row[i]+a[i])%modulus;
                        if (index.equals(symbol)) row[n]=(row[n]+shift*a[i])%modulus;
                    } else for (int j=0;j<=n;j++) row[j]=(row[j]+a[i]*b[j])%modulus;
                }
                squared.put(output.getKey(),row);
            }
            return new Plan(modulus,2*width,limit,symbols,guarded,squared);
        }
    }

    private record Op(String dst, String code, String left, String right) {}

    private final String index;
    private final int start;
    private final int modulus;
    private final List<Op> ops = new ArrayList<>();
    private final List<String> symbols = new ArrayList<>();
    private final Set<String> guarded = new LinkedHashSet<>();
    private int period = 1;

    private ModularRecurrence(String index, int start, int modulus) {
        this.index = index;
        this.start = start;
        this.modulus = modulus;
    }

    static Plan analyze(String index, Map<String,String> initial, Map<String,String> next,
                        List<String> instructions) {
        return analyze(index,initial,next,instructions,false);
    }

    static Plan analyze(String index, Map<String,String> initial, Map<String,String> next,
                        List<String> instructions,boolean reverse) {
        Integer start = reverse ? Integer.valueOf(0) : IR.constant(initial.get(index));
        if (start == null || start < 0 || initial.size()<2 || initial.size()>6 || instructions.size()>32) return null;
        Map<String,Op> ops = new LinkedHashMap<>();
        for (String line : instructions) {
            int at = line.indexOf(" = ");
            if (at < 0) return null;
            Matcher m = IR.BINARY.matcher(line.substring(at+3));
            if (!m.matches()) return null;
            String dst = line.substring(0,at);
            ops.put(dst,new Op(dst,m.group(1),m.group(2),m.group(3)));
        }
        int d = 0;
        for (String name : initial.keySet()) {
            if (name.equals(index)) continue;
            Op out = ops.get(next.get(name));
            if (out == null || !out.code.equals("srem")) return null;
            Integer mod = IR.constant(out.right);
            if (mod == null || mod <= 1 || (d != 0 && d != mod)) return null;
            d = mod;
        }
        ModularRecurrence r = new ModularRecurrence(index,start,d);
        r.ops.addAll(ops.values());
        r.symbols.addAll(initial.keySet());
        for (String name : initial.keySet())
            if (!reverse && !name.equals(index) && !r.guard(initial.get(name))) return null;
        for (Op op : r.ops) {
            for (String x : List.of(op.left,op.right)) {
                if (ops.containsKey(x) || r.symbols.contains(x)) continue;
                Integer value = IR.constant(x);
                if (value != null) {
                    if (value < 0) return null;
                } else {
                    if (!r.guard(x)) return null;
                    r.symbols.add(x);
                }
            }
            Integer right = IR.constant(op.right);
            switch (op.code) {
                case "add" -> {}
                case "sub" -> {
                    if (!reverse || !op.dst.equals(next.get(index)) || !op.left.equals(index)
                            || !"1".equals(op.right)) return null;
                }
                case "mul" -> { if (right==null && IR.constant(op.left)==null) return null; }
                case "shl" -> { if (right==null || right>30) return null; }
                case "srem" -> {
                    if (right==null || right<1) return null;
                    if (right!=d && (reverse || !op.left.equals(index) || !r.includePeriod(right))) return null;
                }
                default -> { return null; }
            }
        }
        if (r.symbols.size()>10) return null;
        int width = reverse ? 32 : r.period * ((64 + r.period - 1)/r.period);
        if ((long)width * ops.size() * r.symbols.size()>250000) return null;
        int cap = Integer.MAX_VALUE;
        while (cap>width && !r.fits(cap)) cap >>>= 1;
        if ((long)start+width>cap) return null;
        return new Plan(d,width,cap,r.symbols,r.guarded,r.compose(next,width));
    }

    private boolean guard(String value) {
        Integer n = IR.constant(value);
        if (n!=null) return n>=0 && n<modulus;
        if (!value.startsWith("%")) return false;
        guarded.add(value);
        return true;
    }

    private boolean includePeriod(int divisor) {
        int x=period, y=divisor;
        while (y!=0) { int t=x%y; x=y; y=t; }
        long lcm=(long)(period/x)*divisor;
        if (lcm>4096) return false;
        period=(int)lcm;
        return true;
    }

    private long upper(Map<String,Long> ranges, String value) {
        Long high=ranges.get(value);
        if (high!=null) return high;
        Integer n=IR.constant(value);
        return n==null ? Long.MAX_VALUE : n;
    }

    private boolean fits(int cap) {
        Map<String,Long> ranges=new LinkedHashMap<>();
        for (String symbol:symbols) ranges.put(symbol,symbol.equals(index) ? cap-1L : modulus-1L);
        for (Op op:ops) {
            long a=upper(ranges,op.left), b=upper(ranges,op.right);
            if (a>Integer.MAX_VALUE || b>Integer.MAX_VALUE) return false;
            long high=switch (op.code) {
                case "mul" -> a*b;
                case "add" -> a+b;
                case "sub" -> a-1; // only i-1, reached under i > nonnegative bound
                case "shl" -> a<<b;
                case "srem" -> Math.min(a,b-1);
                default -> Long.MAX_VALUE;
            };
            if (high>Integer.MAX_VALUE) return false;
            ranges.put(op.dst,high);
        }
        return true;
    }

    private long[] literal(long n) {
        long[] a=new long[symbols.size()+1];
        a[symbols.size()]=n%modulus;
        return a;
    }

    private long[] value(Map<String,long[]> forms, String x) {
        long[] a=forms.get(x);
        return a!=null ? a : literal(IR.constant(x));
    }

    private Map<String,long[]> compose(Map<String,String> next, int width) {
        Map<String,long[]> forms=new LinkedHashMap<>();
        for (int i=0;i<symbols.size();i++) {
            long[] unit=literal(0);
            unit[i]=1;
            forms.put(symbols.get(i),unit);
        }
        Map<String,long[]> state=new LinkedHashMap<>();
        for (int lane=0;lane<width;lane++) {
            for (Op op:ops) {
                long[] a=value(forms,op.left);
                long[] result;
                if (op.code.equals("srem")) {
                    int divisor=IR.constant(op.right);
                    result=divisor==modulus ? a : literal(((long)start+lane)%divisor);
                } else if (op.code.equals("add") || op.code.equals("sub")) {
                    long[] b=value(forms,op.right);
                    result=literal(0);
                    for (int i=0;i<a.length;i++) result[i]=op.code.equals("add")?(a[i]+b[i])%modulus:
                            (a[i]+modulus-b[i])%modulus;
                } else {
                    Integer scale=IR.constant(op.right);
                    if (scale==null) {
                        scale=IR.constant(op.left);
                        a=value(forms,op.right);
                    }
                    if (op.code.equals("shl")) scale=1<<scale;
                    result=literal(0);
                    for (int i=0;i<a.length;i++) result[i]=(a[i]*scale)%modulus;
                }
                forms.put(op.dst,result);
            }
            for (String key:next.keySet()) state.put(key,forms.get(next.get(key)));
            forms.putAll(state);
        }
        state.remove(index);
        return state;
    }
}

record IndexedRecurrence(String state,long a,long b,long c,int period,int modulus,int cap,int width,
                         String variable) {
    private record Form(long x,long i,long c,int period) {
        Form scale(long k) {
            if (k<1 || k>Integer.MAX_VALUE) return null;
            return checked(x*k,i*k,c*k,period);
        }
        Form add(Form other) {
            if (other==null || (i!=0 && other.i!=0 && period!=other.period)) return null;
            return checked(x+other.x,i+other.i,c+other.c,i==0?other.period:period);
        }
        static Form checked(long x,long i,long c,int period) {
            if (x>Integer.MAX_VALUE || i>Integer.MAX_VALUE || c>Integer.MAX_VALUE) return null;
            return new Form(x,i,c,period);
        }
    }

    private static Form form(Map<String,Form> env,String operand) {
        Integer k=IR.constant(operand);
        return k!=null && k>=0 ? new Form(0,0,k,0) : env.get(operand);
    }

    static IndexedRecurrence analyze(String index,Map<String,String> initial,Map<String,String> next,
                                     List<String> body,int start) {
        Set<String> varying=new HashSet<>(initial.keySet());
        for (String line:body) {
            int at=line.indexOf(" = ");
            if (at>=0) varying.add(line.substring(0,at));
        }
        for (String key:initial.keySet()) {
            if (key.equals(index) || initial.get(key).equals("undef")) continue;
            Map<String,Form> env=new HashMap<>();
            env.put(key,new Form(1,0,0,0));
            env.put(index,new Form(0,1,0,0));
            for (String line:body) {
                int at=line.indexOf(" = ");
                if (at<0) continue;
                Matcher op=IR.BINARY.matcher(line.substring(at+3));
                if (!op.matches()) continue;
                String dest=line.substring(0,at);
                Form left=form(env,op.group(2)),right=form(env,op.group(3)), result=null;
                Integer k=IR.constant(op.group(3));
                if (left==null) continue;
                String variable=null;
                if (op.group(1).equals("srem") && k==null && dest.equals(next.get(key)) && left.x>0) {
                    variable=op.group(3);
                    if (!variable.startsWith("%") || varying.contains(variable)) continue;
                    long budget=Integer.MAX_VALUE-left.c;
                    if (left.period>0) budget-=left.i*(left.period-1L);
                    else if (left.i>0) budget/=2;
                    if (budget<left.x) continue;
                    k=(int)Math.min(1L<<19,1+budget/left.x);
                } else if (right==null) continue;
                switch (op.group(1)) {
                    case "add" -> result=left.add(right);
                    case "mul" -> {
                        if (k!=null) result=left.scale(k);
                        else if (left.x==0 && left.i==0) result=right.scale(left.c);
                    }
                    case "shl" -> { if (k!=null && k>=0 && k<=30) result=left.scale(1L<<k); }
                    case "srem" -> {
                        if (k==null || k<2) continue;
                        if (op.group(2).equals(index)) {
                            env.put(dest,new Form(0,1,0,k));
                            continue;
                        }
                        if (!dest.equals(next.get(key)) || left.x==0
                                || (variable==null && (left.i==0 || (k&(k-1))==0))) continue;
                        Integer seed=IR.constant(initial.get(key));
                        if (seed!=null && (seed<0 || seed>=k)) continue;
                        long base=left.x*(k-1L)+left.c;
                        if (base>Integer.MAX_VALUE) continue;
                        long maxIndex=left.i==0 ? Integer.MAX_VALUE :
                                Math.min((Integer.MAX_VALUE-base)/left.i,Long.MAX_VALUE/k/(k-1L)-k);
                        int period=left.period,width=8;
                        int cap=(int)Math.min(Integer.MAX_VALUE,maxIndex+1);
                        if (period!=0) {
                            if (period<4 || start%period!=0 || period-1L>maxIndex) continue;
                            cap=Integer.MAX_VALUE;
                            width=Math.min(period,8);
                            for (int w=width-1;w>=5;w--)
                                if (period%w<period%width) width=w;
                        }
                        if ((long)start+width>cap) continue;
                        return new IndexedRecurrence(key,left.x,left.i,left.c,period,k,cap,width,variable);
                    }
                }
                if (result!=null) env.put(dest,result);
            }
        }
        return null;
    }
}
