package impl;

import java.util.*;
import java.util.regex.*;
import static impl.IR.*;

// Scale a full period only after checking every use of the index and carried sum.
final class CycleReduction {
    private final Optimizer ir;
    private static final Pattern VARIABLE=Pattern.compile("%[A-Za-z_.$][A-Za-z0-9_.$]*");
    private int period=1, upper=Integer.MAX_VALUE;
    private String variable;
    private record Progression(long first,long step,String addend) {}
    private final Set<Progression> guards=new LinkedHashSet<>();
    private static final Pattern PICK=Pattern.compile("select i1 (%\\w+), i32 (\\S+), i32 (\\S+)");

    CycleReduction(Optimizer ir) { this.ir=ir; }

    private static long gcd(long a,long b) {
        while (b!=0) { long t=a%b; a=b; b=t; }
        return a;
    }

    private boolean within(Progression p,int first) {
        if (p.first<Integer.MIN_VALUE || p.first>Integer.MAX_VALUE
                || Math.abs(p.step)>Integer.MAX_VALUE || p.step==0) return false;
        if (p.addend!=null) {
            guards.add(p);
            return guards.size()<=2;
        }
        long room=p.step>0?Integer.MAX_VALUE-p.first:p.first-Integer.MIN_VALUE;
        upper=(int)Math.min(upper,first+1L+room/Math.abs(p.step));
        return true;
    }

    private boolean include(long d,Progression p,int first) {
        if (d<=1) return false;
        if (p.addend==null && (p.step>0?p.first<0:p.first>0)) return false;
        long unit=d/gcd(Math.abs(p.step),d);
        long lcm=(period/gcd(period,unit))*unit;
        if (first+2*lcm>upper) return false;
        period=(int)lcm;
        return true;
    }

    private boolean includeVariable(String divisor,Progression p,Set<String> local) {
        if (!divisor.startsWith("%") || local.contains(divisor)) return false;
        if (p.addend==null && (p.step>0?p.first<0:p.first>0)) return false;
        if (variable!=null && !variable.equals(divisor)) return false;
        variable=divisor;
        return true;
    }

    private boolean periodic(Loop loop,int first,PeriodicMap map) {
        Map<String,Progression> offsets=new HashMap<>();
        Map<String,String> sums=new HashMap<>();
        Set<String> local=new HashSet<>(loop.initial().keySet());
        local.add(loop.condition());
        offsets.put(loop.index(),new Progression(first,1,null));
        for (String k:loop.initial().keySet()) if (!k.equals(loop.index())) sums.put(k,k);
        for (String line:loop.instructions()) {
            int at=line.indexOf(" = ");
            if (at<0 || line.contains("undef") || line.contains("poison")) return false;
            String dst=line.substring(0,at),rhs=line.substring(at+3);
            local.add(dst);
            if (map!=null && map.inputs.containsKey(dst)) {
                if (offsets.containsKey(map.inputs.get(dst))) return false;
                sums.put(dst,map.state);
                continue;
            }
            Matcher op=BINARY.matcher(rhs);
            if (op.matches()) {
                String a=op.group(2),b=op.group(3),kind=op.group(1);
                if ((kind.equals("add") || kind.equals("mul")) && (offsets.containsKey(b) || sums.containsKey(b))) {
                    String t=a; a=b; b=t;
                }
                if (offsets.containsKey(b) || sums.containsKey(b)) return false;
                if (offsets.containsKey(a)) {
                    Integer k=constant(b);
                    Progression p=offsets.get(a), q;
                    if (k==null) {
                        if (kind.equals("srem")) {
                            if (!includeVariable(b,p,local)) return false;
                            continue;
                        }
                        if (!kind.equals("add") || !b.startsWith("%") || local.contains(b) || p.addend!=null) return false;
                        q=new Progression(p.first,p.step,b);
                    } else if (kind.equals("srem")) {
                        if (!include(Math.abs(k.longValue()),p,first)) return false;
                        continue;
                    } else if (kind.equals("add") || kind.equals("sub")) {
                        q=new Progression(p.first+(kind.equals("add")?k.longValue():-k.longValue()),p.step,p.addend);
                    } else if (kind.equals("mul") && p.addend==null) {
                        q=new Progression(p.first*k,p.step*k,null);
                    } else return false;
                    if (!within(q,first)) return false;
                    offsets.put(dst,q);
                } else if (sums.containsKey(a)) {
                    if (!(kind.equals("add") || kind.equals("sub"))) return false;
                    sums.put(dst,sums.get(a));
                }
            } else {
                Matcher choice=PICK.matcher(rhs);
                if (choice.matches() && sums.containsKey(choice.group(2))) {
                    String sum=sums.get(choice.group(2));
                    if (!sum.equals(sums.get(choice.group(3)))) return false;
                    sums.put(dst,sum);
                    continue;
                }
                if (!(rhs.startsWith("load ") || rhs.startsWith("getelementptr ") ||
                        rhs.startsWith("select ") || rhs.startsWith("icmp ") || rhs.startsWith("zext ")
                        || rhs.startsWith("and i32 ") || rhs.startsWith("and i1 ") || rhs.startsWith("or i1 ") || ir.scalarCalls.readOnly(rhs))) return false;
                Matcher uses=VARIABLE.matcher(rhs);
                while (uses.find()) if (sums.containsKey(uses.group()) || offsets.containsKey(uses.group())) return false;
            }
        }
        for (String k:loop.initial().keySet())
            if (!k.equals(loop.index()) && !k.equals(sums.get(loop.next().get(k)))) return false;
        return period>1 || variable!=null;
    }

    boolean run(Map<String,BasicBlock> blocks,Loop l,BasicBlock tail) {
        return run(blocks,l,tail,null);
    }

    boolean run(Map<String,BasicBlock> blocks,Loop l,BasicBlock tail,BasicBlock vector) {
        return run(blocks,l,tail,vector,null);
    }

    boolean run(Map<String,BasicBlock> blocks,Loop l,BasicBlock tail,BasicBlock vector,PeriodicMap map) {
        Integer first=constant(l.start()),end=constant(l.limit());
        if (first==null || first<0 || l.initial().size()<2 || l.initial().size()>5
                || l.instructions().size()>40 || !periodic(l,first,map)) return false;
        long minimum=first+(vector==null?2L:32L)*period;
        if (variable!=null) minimum=first+Math.max(1024L,32L*period);
        if (map!=null) minimum=first+Math.max(2048L,64L*period);
        if (minimum>upper) return false;
        int threshold=(int)minimum;
        if (end!=null && (end<threshold || end>upper)) return false;
        BasicBlock cycle=new BasicBlock("p6cycle"+ir.fresh().substring(6));
        BasicBlock done=new BasicBlock("p6scale"+ir.fresh().substring(6));
        List<String> pre=l.before().lines;
        String branch=pre.remove(pre.size()-1);
        String fallback=tail.name;
        if (vector!=null || map!=null) {
            BasicBlock dispatch=new BasicBlock("p6dispatch"+ir.fresh().substring(6));
            dispatch.lines.add(branch);
            blocks.put(dispatch.name,dispatch);
            Matcher target=Pattern.compile("label %(\\w+)").matcher(branch);
            while (target.find()) {
                BasicBlock to=blocks.get(target.group(1));
                for (int j=0;j<to.lines.size() && to.lines.get(j).contains(" = phi ");j++)
                    to.lines.set(j,to.lines.get(j).replace(", %"+l.before().name+" ]",", %"+dispatch.name+" ]"));
            }
            fallback=dispatch.name;
        }
        String ok=ir.emit(pre,"icmp sge i32 "+l.limit()+", "+threshold);
        if (upper<Integer.MAX_VALUE) {
            String safe=ir.emit(pre,"icmp sle i32 "+l.limit()+", "+upper);
            ok=ir.emit(pre,"and i1 "+ok+", "+safe);
        }
        for (Progression p:guards) {
            String x=ir.emit(pre,"sext i32 "+p.addend+" to i64");
            String a=ir.emit(pre,"add i64 "+x+", "+p.first);
            String n=ir.emit(pre,"sext i32 "+l.limit()+" to i64");
            String span=ir.emit(pre,"sub i64 "+n+", "+(first+1L));
            String shift=ir.emit(pre,"mul i64 "+span+", "+p.step);
            String b=ir.emit(pre,"add i64 "+a+", "+shift);
            String signed=ir.emit(pre,"icmp "+(p.step>0?"sge":"sle")+" i64 "+a+", 0");
            String fits=ir.emit(pre,"icmp "+(p.step>0?"sle i64 "+b+", 2147483647":"sge i64 "+b+", -2147483648"));
            ok=ir.emit(pre,"and i1 "+ok+", "+signed);
            ok=ir.emit(pre,"and i1 "+ok+", "+fits);
        }
        String width=Integer.toString(period), boundary=Integer.toString(first+period);
        if (variable!=null) {
            String divisor=ir.emit(pre,"zext i32 "+variable+" to i64");
            String extent=ir.emit(pre,"mul i64 "+divisor+", "+period);
            String length=ir.emit(pre,"sub i32 "+l.limit()+", "+first);
            String cap=ir.emit(pre,"lshr i32 "+length+", "+(map==null?5:6));
            String maximum=ir.emit(pre,"zext i32 "+cap+" to i64");
            String positive=ir.emit(pre,"icmp sgt i32 "+variable+", 1");
            String small=ir.emit(pre,"icmp ule i64 "+extent+", "+maximum);
            ok=ir.emit(pre,"and i1 "+ok+", "+positive);
            ok=ir.emit(pre,"and i1 "+ok+", "+small);
            width=ir.emit(pre,"trunc i64 "+extent+" to i32");
            boundary=ir.emit(pre,"add i32 "+width+", "+first);
        }
        SignedCycle signed=map==null?null:SignedCycle.match(ir,l,map.state);
        if (map!=null && signed==null) ok=map.guard(l.before(),l.initial().get(map.state),ok);
        pre.add("br i1 "+ok+", label %"+cycle.name+", label %"+fallback);
        Map<String,String> names=new LinkedHashMap<>();
        names.put(l.condition(),"true");
        for (String key:l.initial().keySet()) names.put(key,ir.fresh());
        for (String line:l.instructions()) {
            names.put(line.substring(0,line.indexOf(" = ")),ir.fresh());
            cycle.lines.add(renameValues(line,names));
        }
        String next=names.get(l.next().get(l.index()));
        String more=ir.emit(cycle.lines,"icmp slt i32 "+next+", "+boundary);
        String coefficient=null;
        BasicBlock output=done;
        if (map==null) cycle.lines.add("br i1 "+more+", label %"+cycle.name+", label %"+done.name);
        else if (signed!=null) {
            BasicBlock verify=new BasicBlock("p6checksign"+ir.fresh().substring(6));
            String valid=signed.observe(l.before(),cycle,verify,l.initial(),names);
            cycle.lines.add("br i1 "+more+", label %"+cycle.name+", label %"+verify.name);
            verify.lines.add("br i1 "+valid+", label %"+done.name+", label %"+fallback);
            blocks.put(verify.name,verify);
        } else {
            coefficient=map.probe(blocks,l,cycle,done,fallback,names,more);
            output=new BasicBlock("p6iterate"+ir.fresh().substring(6));
            blocks.put(output.name,output);
        }
        String count=ir.emit(done.lines,"sub i32 "+l.limit()+", "+first);
        String times=ir.emit(done.lines,"sdiv i32 "+count+", "+width);
        String skipped=null;
        if (signed!=null) {
            times=ir.emit(done.lines,"sub i32 "+times+", 1");
            String inner=ir.emit(done.lines,"sub i32 "+times+", 1");
            skipped=ir.emit(done.lines,"zext i32 "+inner+" to i64");
        }
        int pos=0;
        for (String key:l.initial().keySet()) {
            String value=names.get(l.next().get(key));
            boolean index=key.equals(l.index());
            String init=index?first.toString():signed==null?"0":l.initial().get(key);
            cycle.lines.add(pos,names.get(key)+" = phi i32 [ "+init+", %"+l.before().name+
                    " ], [ "+value+", %"+cycle.name+" ]");
            String result;
            if (signed!=null && !index) result=signed.skip(done,value,skipped);
            else if (map!=null && !index)
                result=map.apply(done,output,tail,times,l.initial().get(key),coefficient,value);
            else {
                String scaled=ir.emit(done.lines,"mul i32 "+times+", "+(index?width:value));
                result=ir.emit(done.lines,"add i32 "+l.initial().get(key)+", "+scaled);
            }
            tail.lines.set(pos,tail.lines.get(pos)+", [ "+result+", %"+output.name+" ]");
            pos++;
        }
        done.lines.add("br label %"+(output==done?tail.name:output.name));
        blocks.put(cycle.name,cycle);
        blocks.put(done.name,done);
        return true;
    }
}

final class SignedCycle {
    private final String key,numerator;
    private final int modulus;
    private final Optimizer ir;
    private String stride,absoluteSum;

    private SignedCycle(Optimizer ir,String key,String numerator,int modulus) {
        this.key=key; this.numerator=numerator; this.modulus=modulus; this.ir=ir;
    }

    static SignedCycle match(Optimizer ir,Loop l,String key) {
        Set<String> related=new HashSet<>();
        related.add(key);
        SignedCycle plan=null;
        for (String line:l.instructions()) {
            int at=line.indexOf(" = ");
            if (at<=0) return null;
            String name=line.substring(0,at),rhs=line.substring(at+3);
            Matcher use=REGISTER.matcher(rhs);
            int n=0;
            while (use.find()) if (related.contains(use.group())) n++;
            if (n==0) continue;
            if (plan!=null) return null;
            Matcher op=BINARY.matcher(rhs),sel=CHOICE.matcher(rhs);
            if (name.equals(l.next().get(key))) {
                if (!op.matches() || !op.group(1).equals("srem") || !related.contains(op.group(2))) return null;
                Integer m=constant(op.group(3));
                if (m==null || Math.abs(m)<2) return null;
                plan=new SignedCycle(ir,key,op.group(2),Math.abs(m));
            } else if (n==1 && op.matches() && (op.group(1).equals("add")
                    || (op.group(1).equals("sub") && related.contains(op.group(2))))) {
            } else if (!(n==2 && sel.matches() && related.contains(sel.group(2))
                    && related.contains(sel.group(3)))) return null;
            related.add(name);
        }
        for (var entry:l.next().entrySet())
            if (related.contains(entry.getValue())!=entry.getKey().equals(key)) return null;
        return plan;
    }

    private String op(BasicBlock b,String rhs) { return ir.emit(b.lines,rhs); }
    private String magnitude(BasicBlock b,String x) {
        String mask=op(b,"ashr i32 "+x+", 31");
        String flipped=op(b,"xor i32 "+x+", "+mask);
        return op(b,"sub i32 "+flipped+", "+mask);
    }

    private String accumulate(BasicBlock start,BasicBlock header,BasicBlock b,String type,String action,String x) {
        String prev=ir.fresh(),next=ir.fresh();
        header.lines.add(0,prev+" = phi "+type+" [ 0, %"+start.name+" ], [ "+next+", %"+b.name+" ]");
        b.lines.add(next+" = "+action+" "+type+" "+prev+", "+x);
        return next;
    }

    String observe(BasicBlock anchor,BasicBlock probe,BasicBlock verify,
                   Map<String,String> saved,Map<String,String> names) {
        return observe(anchor,probe,probe,verify,saved,names);
    }

    String observe(BasicBlock anchor,BasicBlock header,BasicBlock probe,BasicBlock verify,
                   Map<String,String> saved,Map<String,String> names) {
        String x=op(probe,"sub i32 "+renameValues(numerator,names)+", "+names.get(key));
        String absolute=magnitude(probe,x);
        absoluteSum=accumulate(anchor,header,probe,"i64","add",op(probe,"zext i32 "+absolute+" to i64"));
        String mask=accumulate(anchor,header,probe,"i32","or",absolute);
        stride=accumulate(anchor,header,probe,"i64","add",op(probe,"sext i32 "+x+" to i64"));
        String small=op(verify,"icmp ule i32 "+mask+", "+(2147483648L-modulus));
        String seed=op(verify,"icmp ult i32 "+magnitude(verify,saved.get(key))+", "+modulus);
        return op(verify,"and i1 "+small+", "+seed);
    }

    String monotone(BasicBlock b) {
        String positive=op(b,"icmp eq i64 "+absoluteSum+", "+stride);
        String inverse=op(b,"sub i64 0, "+stride);
        String negative=op(b,"icmp eq i64 "+absoluteSum+", "+inverse);
        return op(b,"or i1 "+positive+", "+negative);
    }

    String skip(BasicBlock b,String current,String times64) {
        String delta=op(b,"mul i64 "+stride+", "+times64);
        String seed=op(b,"sext i32 "+current+" to i64");
        String sum=op(b,"add i64 "+delta+", "+seed);
        String result=op(b,"srem i64 "+sum+", "+modulus);
        return op(b,"trunc i64 "+result+" to i32");
    }
}

final class OrbitReduction {
    private static final Pattern REG=Pattern.compile("%[A-Za-z_.$][A-Za-z0-9_.$]*");
    private static final Pattern SELECT=Pattern.compile("select i1 (%\\w+), i32 (\\S+), i32 (\\S+)");
    private static final Pattern TARGET=Pattern.compile("label %(\\w+)");
    private static final Pattern SLOT=Pattern.compile("%\\w+ = getelementptr \\[(\\d+) x i32\\], ptr \\S+, i32 0, i32 (\\S+)");
    private final Optimizer ir;

    OrbitReduction(Optimizer ir) { this.ir=ir; }

    static boolean additive(Loop l,String key) {
        Set<String> dependent=new HashSet<>();
        dependent.add(key);
        for (String line:l.instructions()) {
            int at=line.indexOf(" = ");
            String rhs=line.substring(at+3);
            Matcher use=REG.matcher(rhs);
            int count=0;
            while (use.find()) if (dependent.contains(use.group())) count++;
            if (count==0) continue;
            Matcher op=BINARY.matcher(rhs), sel=SELECT.matcher(rhs);
            if (op.matches() && count==1 && (op.group(1).equals("add") ||
                    (op.group(1).equals("sub") && dependent.contains(op.group(2))))) {
                dependent.add(line.substring(0,at));
            } else if (sel.matches() && count==2 && dependent.contains(sel.group(2)) && dependent.contains(sel.group(3))) {
                dependent.add(line.substring(0,at));
            } else return false;
        }
        for (var e:l.next().entrySet())
            if (dependent.contains(e.getValue())!=e.getKey().equals(key)) return false;
        return true;
    }

    private int phase(Loop l) {
        String next=l.next().get(l.index());
        int period=1;
        for (String line:l.instructions()) {
            int at=line.indexOf(" = ");
            if (at<=0 || line.contains("undef") || line.contains("poison")) return 0;
            String rhs=line.substring(at+3);
            if (!BINARY.matcher(rhs).matches() && !rhs.startsWith("select ") && !rhs.startsWith("icmp ")
                    && !rhs.startsWith("load i32, ptr ") && !rhs.startsWith("getelementptr ")
                    && !rhs.startsWith("zext ") && !rhs.startsWith("and ") && !rhs.startsWith("or ")
                    && !ir.scalarCalls.readOnly(rhs)) return 0;
            Matcher use=REG.matcher(rhs);
            while (use.find()) {
                if (use.group().equals(next)) return 0;
                if (!use.group().equals(l.index()) || line.substring(0,at).equals(next)) continue;
                Matcher m=BINARY.matcher(rhs);
                if (!m.matches() || !m.group(1).equals("srem") || !m.group(2).equals(l.index())) return 0;
                Integer d=constant(m.group(3));
                if (d==null || d<1 || d>16384) return 0;
                int a=period,b=d;
                while (b!=0) { int rem=a%b; a=b; b=rem; }
                period=(period/a)*d;
                if (period>16384) return 0;
            }
        }
        for (var e:l.next().entrySet()) if (!e.getKey().equals(l.index()) &&
                (e.getValue().equals(l.index()) || e.getValue().equals(next))) return 0;
        return period;
    }

    private String op(BasicBlock b,String rhs) { return ir.emit(b.lines,rhs); }

    private int capacity(Loop l,List<String> exact,int period) {
        long space=period;
        for (String state:exact) {
            String name=l.next().get(state);
            long size=constant(name)!=null || name.equals(state)?1:0;
            for (String line:l.instructions()) if (line.startsWith(name+" = srem i32 ")) {
                Integer m=constant(line.substring(line.lastIndexOf(", ")+2));
                if (m!=null) size=2*Math.abs((long)m)-1;
            }
            if (size<=0 || size>Integer.MAX_VALUE/space) return Integer.MAX_VALUE;
            space*=size;
        }
        return (int)space;
    }

    void run(Map<String,BasicBlock> blocks,Loop l,BasicBlock fast) {
        if (!l.start().equals("0") || l.initial().size()<2 || l.initial().size()>4
                || l.initial().containsValue("undef") || l.next().containsValue("undef")
                || l.instructions().size()>48 || l.limit().equals("undef")) return;
        Integer n=constant(l.limit());
        if (n!=null && n<16384) return;
        int period=phase(l);
        if (period==0) return;
        if (period>1 && IndexedRecurrence.analyze(l.index(),l.initial(),l.next(),l.instructions(),0)!=null)
            return;
        Set<String> sums=new LinkedHashSet<>();
        Map<String,SignedCycle> modular=new LinkedHashMap<>();
        List<String> exact=new ArrayList<>();
        for (String key:l.initial().keySet()) if (!key.equals(l.index())) {
            if (additive(l,key)) sums.add(key);
            else {
                SignedCycle plan=SignedCycle.match(ir,l,key);
                if (plan==null) exact.add(key);
                else modular.put(key,plan);
            }
        }
        if (exact.isEmpty() && !modular.isEmpty()) {
            String key=modular.keySet().iterator().next();
            exact.add(key);
            modular.remove(key);
        }
        PeriodicMap affine=null;
        if (exact.size()>=2) {
            for (String key:exact) {
                affine=PeriodicMap.forOrbit(ir,l,key);
                if (affine!=null) break;
            }
            if (affine!=null) exact.remove(affine.state);
        }
        if (exact.isEmpty()) return;
        int estimate=capacity(l,exact,period);
        if (exact.size()==1 && sums.isEmpty() && modular.isEmpty() && affine==null) {
            if (estimate>1048576 || ModularRecurrence.analyze(l.index(),l.initial(),l.next(),l.instructions())!=null)
                return;
            String edge=terminator(l.before());
            if (!edge.equals("br label %"+fast.name)
                    && !edge.endsWith(", label %"+fast.name+", label %"+l.head().name)) return;
        }
        if (sums.isEmpty() && modular.isEmpty() && affine==null && estimate>1048576) return;
        String state=exact.get(0);
        String id=ir.fresh().substring(6);
        BasicBlock before=l.before(), dispatch=new BasicBlock("p6default"+id),
                anchor=new BasicBlock("p6anchor"+id), probe=new BasicBlock("p6probe"+id),
                test=new BasicBlock("p6test"+id), found=new BasicBlock("p6repeat"+id);
        Map<String,String> saved=new LinkedHashMap<>(), names=new LinkedHashMap<>(), after=new LinkedHashMap<>();
        for (String key:l.initial().keySet()) {
            saved.put(key,ir.fresh());
            names.put(key,ir.fresh());
        }
        names.put(l.condition(),"true");
        for (String line:l.instructions()) {
            String dest=line.substring(0,line.indexOf(" = "));
            names.put(dest,ir.fresh());
            probe.lines.add(renameValues(line,names));
        }
        for (String key:l.initial().keySet()) {
            String value=renameValues(l.next().get(key),names);
            after.put(key,value);
            anchor.lines.add(saved.get(key)+" = phi i32 [ "+l.initial().get(key)+", %"+before.name+" ], [ "+value+", %"+test.name+" ]");
            probe.lines.add(anchor.lines.size()-1,names.get(key)+" = phi i32 [ "+saved.get(key)+", %"
                    +anchor.name+" ], [ "+value+", %"+probe.name+" ]");
        }
        String original=before.lines.remove(before.lines.size()-1);
        dispatch.lines.add(original);
        Matcher target=TARGET.matcher(original);
        while (target.find()) {
            BasicBlock block=blocks.get(target.group(1));
            for (int j=0;j<block.lines.size() && block.lines.get(j).contains(" = phi ");j++)
                block.lines.set(j,block.lines.get(j).replace(", %"+before.name+" ]",", %"+dispatch.name+" ]"));
        }
        String enter=op(before,"icmp sge i32 "+l.limit()+", 16384");
        String cap=op(before,"lshr i32 "+l.limit()+", 7");
        if (exact.size()>1 && estimate<Integer.MAX_VALUE) {
            String small=op(before,"lshr i32 "+l.limit()+", 5");
            String enough=op(before,"icmp ule i32 "+estimate+", "+small);
            String extended=op(before,"lshr i32 "+l.limit()+", 4");
            cap=op(before,"select i1 "+enough+", i32 "+extended+", i32 "+cap);
        }
        if (exact.size()==1 && period==1) for (String line:l.instructions()) {
            Matcher ptr=SLOT.matcher(line);
            if (ptr.matches() && ptr.group(2).equals(state)) {
                Integer size=constant(ptr.group(1));
                if (size!=null && size>0 && size<=Integer.MAX_VALUE/8) {
                    long extended=3L*size+256;
                    String small=op(before,"icmp sge i32 "+l.limit()+", "+(8*size));
                    cap=op(before,"select i1 "+small+", i32 "+extended+", i32 "+cap);
                }
                break;
            }
            if (!line.startsWith(l.next().get(state)+" = srem i32 ")) continue;
            String m=line.substring(line.lastIndexOf(", ")+2);
            if (l.initial().containsKey(m) || m.equals(l.condition())
                    || l.instructions().stream().anyMatch(s->s.startsWith(m+" = "))) break;
            String extended=op(before,"lshr i32 "+l.limit()+", 4");
            String allowance=op(before,"lshr i32 "+l.limit()+", "+(modular.isEmpty()?6:5));
            String small=op(before,"icmp ule i32 "+m+", "+allowance);
            cap=op(before,"select i1 "+small+", i32 "+extended+", i32 "+cap);
        }
        if (exact.size()==1 && period>1 && estimate<=16777216) {
            String allowance=op(before,"lshr i32 "+l.limit()+", 4");
            String enough=op(before,"icmp ule i32 "+estimate+", "+allowance);
            String longer=op(before,"lshr i32 "+l.limit()+", 3");
            cap=op(before,"select i1 "+enough+", i32 "+longer+", i32 "+cap);
        }
        String circular=null;
        if (exact.size()==1 && period==1) {
            int d=ir.recurrences.permutationSize(l,state);
            if (d>256) {
                circular=op(before,"icmp ult i32 "+l.initial().get(state)+", "+d);
                String longRun=op(before,"icmp sge i32 "+l.limit()+", "+(12*d));
                String fullRun=op(before,"and i1 "+circular+", "+longRun);
                cap=op(before,"select i1 "+fullRun+", i32 "+d+", i32 "+cap);
            }
        }
        before.lines.add("br i1 "+enter+", label %"+anchor.name+", label %"+dispatch.name);
        String first=saved.get(l.index()), end=after.get(l.index());
        String twice=op(anchor,"add i32 "+first+", "+first);
        String bound=op(anchor,"add i32 "+twice+", 256");
        String shorter=op(anchor,"icmp slt i32 "+bound+", "+cap);
        String stop=op(anchor,"select i1 "+shorter+", i32 "+bound+", i32 "+cap);
        if (circular!=null) stop=op(anchor,"select i1 "+circular+", i32 "+cap+", i32 "+stop);
        anchor.lines.add("br label %"+probe.name);
        String same=op(probe,"icmp eq i32 "+after.get(state)+", "+saved.get(state));
        for (int i=1;i<exact.size();i++) {
            String member=exact.get(i);
            String equal=op(probe,"icmp eq i32 "+after.get(member)+", "+saved.get(member));
            same=op(probe,"and i1 "+same+", "+equal);
        }
        String steps=op(probe,"sub i32 "+end+", "+first);
        if (period>1) {
            String offset=op(probe,"srem i32 "+steps+", "+period);
            String aligned=op(probe,"icmp eq i32 "+offset+", 0");
            same=op(probe,"and i1 "+same+", "+aligned);
        }
        String full=op(probe,"icmp eq i32 "+end+", "+stop);
        String done=op(probe,"or i1 "+same+", "+full);
        BasicBlock retry=new BasicBlock("p6retry"+id);
        BasicBlock accept=found;
        if (!modular.isEmpty() || affine!=null) {
            accept=new BasicBlock("p6signed"+id);
            String valid=affine==null?null:affine.observe(anchor,probe,accept,saved,names);
            for (SignedCycle p:modular.values()) {
                String ok=p.observe(anchor,probe,accept,saved,names);
                valid=valid==null?ok:op(accept,"and i1 "+valid+", "+ok);
            }
            accept.lines.add("br i1 "+valid+", label %"+found.name+", label %"+dispatch.name);
            blocks.put(accept.name,accept);
        }
        probe.lines.add("br i1 "+done+", label %"+retry.name+", label %"+probe.name);
        retry.lines.add("br i1 "+same+", label %"+accept.name+", label %"+test.name);
        String more=op(test,"icmp slt i32 "+end+", "+cap);
        test.lines.add("br i1 "+more+", label %"+anchor.name+", label %"+dispatch.name);

        String left=op(found,"sub i32 "+l.limit()+", "+end);
        String times=op(found,"sdiv i32 "+left+", "+steps);
        String times64=null;
        if (!modular.isEmpty()) {
            String moreThanOne=op(found,"icmp sgt i32 "+times+", 1");
            String fewer=op(found,"sub i32 "+times+", 1");
            String keepLast=op(found,"select i1 "+moreThanOne+", i32 "+fewer+", i32 0");
            String forward=null;
            for (SignedCycle p:modular.values()) {
                String ok=p.monotone(found);
                forward=forward==null?ok:op(found,"and i1 "+forward+", "+ok);
            }
            times=op(found,"select i1 "+forward+", i32 "+times+", i32 "+keepLast);
            times64=op(found,"zext i32 "+times+" to i64");
        }
        BasicBlock output=affine==null?found:new BasicBlock("p6affine"+id);
        int pos=0;
        for (String key:l.initial().keySet()) {
            String value=after.get(key);
            if (affine!=null && affine.state.equals(key))
                value=affine.skip(found,output,l.head(),times,saved.get(key),value);
            else if (modular.containsKey(key)) value=modular.get(key).skip(found,value,times64);
            else if (sums.contains(key) || key.equals(l.index())) {
                String delta=key.equals(l.index())?steps:op(found,"sub i32 "+value+", "+saved.get(key));
                String change=op(found,"mul i32 "+times+", "+delta);
                value=op(found,"add i32 "+value+", "+change);
            }
            l.head().lines.set(pos,l.head().lines.get(pos)+", [ "+value+", %"+output.name+" ]");
            pos++;
        }
        if (affine!=null) blocks.put(output.name,output);
        found.lines.add("br label %"+(affine==null?l.head():output).name);
        for (BasicBlock block:List.of(dispatch,anchor,probe,retry,test,found)) blocks.put(block.name,block);
    }
}

final class PeriodicMap {
    private static final Pattern VARIABLE=Pattern.compile("%[A-Za-z_.$][A-Za-z0-9_.$]*");
    private record Term(boolean subtract,String operand) {}
    final String state;
    final Map<String,String> inputs=new HashMap<>();
    private final List<Term> terms=new ArrayList<>();
    private final Optimizer ir;
    private String multiplier="1";
    private String product,numerator,coefficient;
    private int modulus;

    private PeriodicMap(Optimizer ir,String state) { this.ir=ir;this.state=state; }

    static void tryFold(Optimizer ir,Map<String,BasicBlock> blocks,Loop l) {
        if (l.initial().size()!=2 || l.instructions().size()>32 || l.initial().containsValue("undef")
                || constant(l.start())==null || l.limit().equals("undef")) return;
        String key=l.initial().keySet().stream().filter(k->!k.equals(l.index())).findFirst().orElseThrow();
        String last=l.next().get(key);
        if (l.instructions().stream().noneMatch(s->s.startsWith(last+" = srem i32 "))) return;
        if (ModularRecurrence.analyze(l.index(),l.initial(),l.next(),l.instructions())!=null) return;
        PeriodicMap plan=new PeriodicMap(ir,key);
        if (plan.match(l,last,false)) new CycleReduction(ir).run(blocks,l,l.head(),null,plan);
    }

    static PeriodicMap forOrbit(Optimizer ir,Loop l,String key) {
        String last=l.next().get(key);
        boolean wrap=l.instructions().stream().noneMatch(s->s.startsWith(last+" = srem i32 "));
        PeriodicMap plan=new PeriodicMap(ir,key);
        if (!plan.match(l,last,wrap) || plan.product==null) return null;
        for (var e:l.next().entrySet()) if (!e.getKey().equals(key)
                && (e.getValue().equals(key) || plan.inputs.containsKey(e.getValue()))) return null;
        return plan;
    }

    private boolean match(Loop l,String last,boolean wrap) {
        String prev=state;
        Set<String> dependent=new HashSet<>();
        dependent.add(state);
        for (String line:l.instructions()) {
            int at=line.indexOf(" = ");
            if (at<0) return false;
            String dest=line.substring(0,at),rhs=line.substring(at+3);
            Matcher m=VARIABLE.matcher(rhs);
            int uses=0;
            while (m.find()) if (dependent.contains(m.group())) uses++;
            if (uses==0) continue;
            Matcher op=BINARY.matcher(rhs);
            if (uses!=1 || !op.matches() || modulus!=0) return false;
            String a=op.group(2), b=op.group(3), kind=op.group(1);
            if (prev.equals(b) && (kind.equals("mul") || kind.equals("add"))) { b=a;a=prev; }
            if (!prev.equals(a)) return false;
            if (!wrap && dest.equals(last)) {
                Integer d=constant(b);
                if (!kind.equals("srem") || d==null || d<2) return false;
                modulus=d;
                numerator=prev;
            } else if (kind.equals("mul") && prev.equals(state)) {
                multiplier=b;
                product=dest;
            }
            else if ((kind.equals("add") || kind.equals("sub")) && terms.size()<4)
                terms.add(new Term(kind.equals("sub"),b));
            else return false;
            inputs.put(dest,b);
            dependent.add(dest);
            prev=dest;
        }
        if (wrap) return prev.equals(last);
        if (modulus==0 || !prev.equals(last)) return false;
        Integer k=constant(multiplier);
        return k==null || (k>=0 && k<=Integer.MAX_VALUE/(modulus-1));
    }

    private String op(BasicBlock b,String rhs) { return ir.emit(b.lines,rhs); }

    String observe(BasicBlock anchor,BasicBlock cycle,BasicBlock verify,
                   Map<String,String> saved,Map<String,String> names) {
        String a=renameValues(multiplier,names);
        String acc=ir.fresh();
        if (modulus==0) {
            coefficient=op(cycle,"mul i32 "+acc+", "+a);
            cycle.lines.add(0,acc+" = phi i32 [ 1, %"+anchor.name+" ], [ "+coefficient+", %"+cycle.name+" ]");
            return "true";
        }
        String b=op(cycle,"sub i32 "+names.get(numerator)+", "+names.get(product));
        String legal=op(cycle,"icmp ule i32 "+a+", "+Integer.MAX_VALUE/(modulus-1));
        String top=op(cycle,"mul i32 "+a+", "+(modulus-1));
        String room=op(cycle,"sub i32 2147483647, "+top);
        String fits=op(cycle,"icmp ule i32 "+b+", "+room);
        String safe=op(cycle,"and i1 "+legal+", "+fits);
        String prior=ir.fresh();
        String valid=op(cycle,"and i1 "+prior+", "+safe);
        cycle.lines.add(0,prior+" = phi i1 [ true, %"+anchor.name+" ], [ "+valid+", %"+cycle.name+" ]");
        String wa=op(cycle,"zext i32 "+a+" to i64");
        String step=op(cycle,"mul i64 "+acc+", "+wa);
        String reduced=op(cycle,"urem i64 "+step+", "+modulus);
        cycle.lines.add(0,acc+" = phi i64 [ 1, %"+anchor.name+" ], [ "+reduced+", %"+cycle.name+" ]");
        coefficient=op(verify,"trunc i64 "+reduced+" to i32");
        return guard(verify,saved.get(state),valid);
    }

    String skip(BasicBlock from,BasicBlock power,BasicBlock tail,String times,String initial,String current) {
        String bias;
        if (modulus==0) {
            String term=op(from,"mul i32 "+initial+", "+coefficient);
            bias=op(from,"sub i32 "+current+", "+term);
        } else {
            String x=op(from,"zext i32 "+initial+" to i64");
            String a=op(from,"zext i32 "+coefficient+" to i64");
            String ax=op(from,"mul i64 "+x+", "+a);
            String reduced=op(from,"urem i64 "+ax+", "+modulus);
            String term=op(from,"trunc i64 "+reduced+" to i32");
            String diff=op(from,"sub i32 "+current+", "+term);
            String negative=op(from,"icmp slt i32 "+diff+", 0");
            String positive=op(from,"add i32 "+diff+", "+modulus);
            bias=op(from,"select i1 "+negative+", i32 "+positive+", i32 "+diff);
        }
        return ir.recurrences.repeatPeriodic(power,from,tail,times,current,coefficient,bias,
                modulus==0?null:Integer.toString(modulus));
    }

    String guard(BasicBlock before,String initial,String enabled) {
        String small=op(before,"icmp ult i32 "+initial+", "+modulus);
        return op(before,"and i1 "+enabled+", "+small);
    }

    String probe(Map<String,BasicBlock> blocks,Loop l,BasicBlock cycle,BasicBlock done,
                 String fallback,Map<String,String> names,String more) {
        String a=renameValues(multiplier,names);
        String ok=op(cycle,"icmp ule i32 "+a+", "+Integer.MAX_VALUE/(modulus-1));
        String wa=op(cycle,"zext i32 "+a+" to i64");
        String top=op(cycle,"mul i32 "+a+", "+(modulus-1));
        String room=op(cycle,"sub i32 2147483647, "+top);
        String sum="0";
        for (Term t:terms) {
            sum=op(cycle,(t.subtract?"sub":"add")+" i32 "+sum+", "+renameValues(t.operand,names));
        }
        String fits=op(cycle,"icmp ule i32 "+sum+", "+room);
        ok=op(cycle,"and i1 "+ok+", "+fits);
        String coefficient="1";
        if (!multiplier.equals("1")) {
            String product=ir.fresh();
            String wide=op(cycle,"mul i64 "+product+", "+wa);
            String step=op(cycle,"urem i64 "+wide+", "+modulus);
            cycle.lines.add(0,product+" = phi i64 [ 1, %"+l.before().name+" ], [ "+step+", %"+cycle.name+" ]");
            coefficient=op(cycle,"trunc i64 "+step+" to i32");
        }
        String proceed=op(cycle,"and i1 "+more+", "+ok);
        BasicBlock check=new BasicBlock("p6verify"+ir.fresh().substring(6));
        cycle.lines.add("br i1 "+proceed+", label %"+cycle.name+", label %"+check.name);
        check.lines.add("br i1 "+ok+", label %"+done.name+", label %"+fallback);
        blocks.put(check.name,check);
        return coefficient;
    }

    String apply(BasicBlock done,BasicBlock power,BasicBlock tail,String times,
                 String initial,String a,String b) {
        return ir.recurrences.repeatPeriodic(power,done,tail,times,initial,a,b,Integer.toString(modulus));
    }
}

final class PeriodicRuns {
    private final Optimizer ir;
    PeriodicRuns(Optimizer ir) { this.ir=ir; }
    private String op(BasicBlock b,String rhs) { return ir.emit(b.lines,rhs); }
    private String rhs(String line) { return line.substring(line.indexOf(" = ")+3); }
    private String within(BasicBlock b,String x,int max) {
        String shifted=op(b,"add i32 "+x+", "+max);
        return op(b,"icmp ule i32 "+shifted+", "+(2L*max));
    }

    boolean run(Map<String,BasicBlock> blocks,BasicBlock head) {
        if (head.predecessors.size()!=2 || head.lines.size()<3 || head.lines.size()>12) return false;
        Matcher branch=COND.matcher(terminator(head));
        if (!branch.matches()) return false;
        String cmp=head.lines.get(head.lines.size()-2);
        if (!cmp.startsWith(branch.group(1)+" = ")) return false;
        Matcher guard=COMPARE.matcher(rhs(cmp));
        if (!guard.matches() || !guard.group(1).equals("slt")) return false;
        String index=guard.group(2), bound=guard.group(3);
        BasicBlock test=blocks.get(branch.group(2));
        if (test.predecessors.size()!=1 || test.lines.size()!=3) return false;
        Matcher cond=COND.matcher(terminator(test));
        if (!cond.matches() || !test.lines.get(1).startsWith(cond.group(1)+" = ")) return false;
        Matcher eq=COMPARE.matcher(rhs(test.lines.get(1))), rem=BINARY.matcher(rhs(test.lines.get(0)));
        if (!eq.matches() || !(eq.group(1).equals("eq") || eq.group(1).equals("ne"))
                || !rem.matches() || !rem.group(1).equals("srem") || !rem.group(2).equals(index)
                || !test.lines.get(0).startsWith(eq.group(2)+" = ")) return false;
        String phase=eq.group(2);
        Integer target=constant(eq.group(3)), period=constant(rem.group(3));
        if (target==null || target<0 || period==null || period<16 || target>=period) return false;
        BasicBlock idle=blocks.get(cond.group(eq.group(1).equals("eq")?3:2));
        if (idle.lines.size()!=1 || idle.predecessors.size()!=1 || !terminator(idle).startsWith("br label %")) return false;
        BasicBlock latch=blocks.get(terminator(idle).substring(10));
        if (latch==head || latch.lines.size()>18 || !head.predecessors.contains(latch)
                || !terminator(latch).equals("br label %"+head.name)) return false;
        BasicBlock pre=head.predecessors.get(head.predecessors.get(0)==latch?1:0);
        Map<String,String> inactive=new LinkedHashMap<>(), scalar=new LinkedHashMap<>();
        for (String line:latch.lines.subList(0,latch.lines.size()-1)) {
            int eqAt=line.indexOf(" = ");
            if (eqAt<0) return false;
            String dest=line.substring(0,eqAt);
            if (line.contains(" = phi i32 ")) {
                String from=edgeValue(line,idle.name);
                if (from==null) return false;
                inactive.put(dest,from);
            } else scalar.put(dest,renameValues(rhs(line),inactive));
        }
        String accumulator=null, update=null;
        List<String> keys=new ArrayList<>();
        for (String line:head.lines.subList(0,head.lines.size()-2)) {
            if (!line.contains(" = phi i32 ")) return false;
            String key=line.split(" = ")[0], value=edgeValue(line,latch.name);
            if (value==null || key.equals(bound)) return false;
            value=inactive.getOrDefault(value,value);
            keys.add(key);
            if (key.equals(index)) {
                String seed=edgeValue(line,pre.name);
                if (seed==null || constant(seed)==null || constant(seed)<0 || !("add i32 "+index+", 1").equals(scalar.remove(value)))
                    return false;
            } else if (!value.equals(key)) {
                if (accumulator!=null) return false;
                accumulator=key;
                update=value;
            }
        }
        if (!keys.contains(index)) return false;
        Integer modulus=null;
        if (update!=null) {
            Matcher reduce=BINARY.matcher(scalar.getOrDefault(update,""));
            if (reduce.matches() && reduce.group(1).equals("srem")) {
                modulus=constant(reduce.group(3));
                if (modulus==null || modulus<=1) return false;
                scalar.remove(update);
                update=reduce.group(2);
            }
        }
        Map<String,Integer> coefficients=new HashMap<>();
        Map<String,String> substitutions=new LinkedHashMap<>();
        if (accumulator!=null) {
            coefficients.put(accumulator,1);
            substitutions.put(accumulator,"0");
        }
        List<String> code=new ArrayList<>();
        Set<String> varying=new HashSet<>(List.of(index,phase));
        for (String line:latch.lines) {
            int at=line.indexOf(" = ");
            if (at>0 && !line.contains(" = phi ")) varying.add(line.substring(0,at));
        }
        for (var entry:scalar.entrySet()) {
            Matcher operation=BINARY.matcher(entry.getValue());
            if (!operation.matches() || !(operation.group(1).equals("add") || operation.group(1).equals("sub"))) return false;
            String a=operation.group(2), b=operation.group(3);
            if (varying.contains(a) || varying.contains(b)) return false;
            int sign=operation.group(1).equals("add")?1:-1;
            coefficients.put(entry.getKey(),coefficients.getOrDefault(a,0)+sign*coefficients.getOrDefault(b,0));
            String fresh=ir.emit(code,renameValues(entry.getValue(),substitutions));
            substitutions.put(entry.getKey(),fresh);
            varying.remove(entry.getKey());
        }
        if (accumulator!=null && (coefficients.getOrDefault(update,0)!=1 || !substitutions.containsKey(update))) return false;
        String delta=update==null?null:substitutions.get(update);
        BasicBlock batch=new BasicBlock("p6run"+ir.fresh().substring(1));
        idle.lines.clear();
        idle.lines.addAll(code);
        String diff=op(idle,"sub i32 "+target+", "+phase);
        String past=op(idle,"icmp slt i32 "+diff+", 0");
        String wrapped=op(idle,"add i32 "+diff+", "+period);
        String gap=op(idle,"select i1 "+past+", i32 "+wrapped+", i32 "+diff);
        String left=op(idle,"sub i32 "+bound+", "+index);
        String shorter=op(idle,"icmp slt i32 "+gap+", "+left);
        String n=op(idle,"select i1 "+shorter+", i32 "+gap+", i32 "+left);
        String take=op(idle,"icmp sgt i32 "+n+", 1");
        String answer=null;
        if (accumulator!=null && modulus!=null) {
            String seedOK=within(idle,accumulator,modulus-1);
            String stepOK=within(idle,delta,Integer.MAX_VALUE-(modulus-1));
            take=op(idle,"and i1 "+take+", "+seedOK);
            take=op(idle,"and i1 "+take+", "+stepOK);
            String d=op(batch,"sext i32 "+delta+" to i64");
            String times=op(batch,"zext i32 "+n+" to i64");
            String total=op(batch,"mul i64 "+d+", "+times);
            String base=op(batch,"sext i32 "+accumulator+" to i64");
            String sum=op(batch,"add i64 "+base+", "+total);
            String residue=op(batch,"srem i64 "+sum+", "+modulus);
            answer=op(batch,"trunc i64 "+residue+" to i32");
        } else if (accumulator!=null) {
            String total=op(batch,"mul i32 "+n+", "+delta);
            answer=op(batch,"add i32 "+accumulator+", "+total);
        }
        idle.lines.add("br i1 "+take+", label %"+batch.name+", label %"+latch.name);
        String next=op(batch,"add i32 "+index+", "+n);
        batch.lines.add("br label %"+head.name);
        for (int i=0;i<keys.size();i++) {
            String key=keys.get(i), value=key.equals(index)?next:key.equals(accumulator)?answer:key;
            head.lines.set(i,head.lines.get(i)+", [ "+value+", %"+batch.name+" ]");
        }
        blocks.put(batch.name,batch);
        return true;
    }
}

// Split a periodic condition at its change points. A failed guard keeps the original iterations.
final class PhaseBatch {
    private final Optimizer ir;
    private final Loop l;
    private final Map<String,String> defs=new LinkedHashMap<>();
    private final Map<String,String> held=new HashMap<>();
    private final Set<Integer> events=new TreeSet<>();
    private record Test(int phase,boolean equality) {}
    private final Map<String,Test> tests=new HashMap<>();
    private record Part(String value,int sign) {}
    private record Sum(String name,int modulus,List<Part> terms,int slope,Part saw) {}
    private final Map<String,Integer> periods=new HashMap<>();
    private final List<Sum> sums=new ArrayList<>();
    private static final Pattern PICK=Pattern.compile("select i1 (%\\w+), i32 ([^,]+), i32 (\\S+)");
    private int period,first;
    private String remainder;
    private final Map<String,String> current=new LinkedHashMap<>();
    private final List<String> code=new ArrayList<>();
    private String valid;
    private boolean combineFirst=true;

    PhaseBatch(Optimizer ir,Loop loop) { this.ir=ir; l=loop; }

    private boolean gather() {
        for (String line:l.instructions()) {
            int at=line.indexOf(" = ");
            if (at<0 || line.contains("undef") || line.contains("poison")) return false;
            String dst=line.substring(0,at),rhs=line.substring(at+3);
            defs.put(dst,rhs);
            Matcher b=BINARY.matcher(rhs),c=COMPARE.matcher(rhs);
            if (b.matches()) {
                Integer d=constant(b.group(3));
                String op=b.group(1);
                if ((op.equals("sdiv") || op.equals("srem")) && (d==null || d==0 || d==-1)) return false;
                if (op.equals("shl") && (d==null || d<0 || d>=32)) return false;
                if (op.equals("srem") && b.group(2).equals(l.index()) && d>=2) {
                    periods.put(dst,d);
                    if (remainder==null && d>=8) {
                        period=d;
                        remainder=dst;
                    }
                }
            } else if (c.matches()) {
                if (!(c.group(1).equals("eq") || c.group(1).equals("ne")) || remainder==null) continue;
                Integer k=c.group(2).equals(remainder)?constant(c.group(3)):
                        c.group(3).equals(remainder)?constant(c.group(2)):null;
                if (k!=null && k>=0 && k<period)
                    tests.put(dst,new Test(k,c.group(1).equals("eq")));
            } else if (!PICK.matcher(rhs).matches() && !rhs.startsWith("zext i1 ")) return false;
        }
        if (tests.isEmpty() || (long)first+period>Integer.MAX_VALUE) return false;
        for (String name:l.initial().keySet()) {
            if (name.equals(l.index())) continue;
            String next=l.next().get(name);
            Matcher pick=PICK.matcher(defs.getOrDefault(next,""));
            if (!pick.matches()) continue;
            Test t=tests.get(pick.group(1));
            if (t==null || !name.equals(pick.group(t.equality?3:2))) continue;
            held.put(next,name);
            held.put(name,name);
            events.add((int)(((long)t.phase+period-first%period)%period));
        }
        if (events.isEmpty() || events.size()>6 || events.size()*3>period
                || events.size()*defs.size()>240) return false;
        for (String name:l.initial().keySet()) {
            if (name.equals(l.index()) || held.containsKey(name)) continue;
            String value=l.next().get(name);
            int modulus=0;
            Matcher op=BINARY.matcher(defs.getOrDefault(value,""));
            if (op.matches() && op.group(1).equals("srem")) {
                modulus=constant(op.group(3));
                if (modulus<2) return false;
                value=op.group(2);
            }
            List<Part> terms=new ArrayList<>();
            if (!linear(value,name,1,terms,0)) return false;
            if (terms.stream().filter(t->t.value.equals(name)).mapToInt(Part::sign).sum()!=1) return false;
            terms.removeIf(t->t.value.equals(name));
            if (terms.isEmpty() || sums.size()==3) return false;
            int slope=terms.stream().filter(t->t.value.equals(l.index())).mapToInt(Part::sign).sum();
            if (Math.abs((long)slope)*period>Integer.MAX_VALUE) return false;
            List<Part> saws=terms.stream().filter(t->periods.containsKey(t.value)).toList();
            if (saws.size()>1 || (!saws.isEmpty() && slope!=0)) return false;
            terms.removeAll(saws);
            sums.add(new Sum(name,modulus,terms,slope,saws.isEmpty()?null:saws.get(0)));
        }
        return true;
    }

    private boolean linear(String value,String name,int sign,List<Part> parts,int depth) {
        if (depth>6 || parts.size()>7) return false;
        if (value.equals(name) || value.equals(l.index()) || periods.containsKey(value) || held.containsKey(value)
                || (!defs.containsKey(value) && !l.initial().containsKey(value) && !value.equals(l.condition()))) {
            if (value.equals(held.get(value))) combineFirst=false;
            parts.add(new Part(held.getOrDefault(value,value),sign));
            return true;
        }
        Matcher op=BINARY.matcher(defs.getOrDefault(value,""));
        if (!op.matches()) return false;
        if (!(op.group(1).equals("add") || op.group(1).equals("sub"))) {
            if (!stationary(value,depth)) return false;
            parts.add(new Part(value,sign));
            return true;
        }
        return linear(op.group(2),name,sign,parts,depth+1)
                && linear(op.group(3),name,op.group(1).equals("sub")?-sign:sign,parts,depth+1);
    }

    private String op(String rhs) { return ir.emit(code,rhs); }

    private boolean stationary(String x,int depth) {
        if (held.containsKey(x)) {
            if (x.equals(held.get(x))) combineFirst=false;
            return true;
        }
        if (l.initial().containsKey(x) || x.equals(l.condition()) || depth>5) return false;
        if (!defs.containsKey(x)) return true;
        Matcher b=BINARY.matcher(defs.get(x));
        return b.matches() && stationary(b.group(2),depth+1) && stationary(b.group(3),depth+1);
    }

    private String evaluate(String x,Map<String,String> memo) {
        if (held.containsKey(x)) return current.get(held.get(x));
        if (memo.containsKey(x)) return memo.get(x);
        if (!defs.containsKey(x)) return current.getOrDefault(x,x);
        Matcher b=BINARY.matcher(defs.get(x));
        if (!b.matches()) throw new IllegalStateException("varying interval");
        String a=evaluate(b.group(2),memo),c=evaluate(b.group(3),memo);
        String value=op(b.group(1)+" i32 "+a+", "+c);
        memo.put(x,value);
        return value;
    }

    private String prefix(String u,int k) {
        String a=op("zext i32 "+u+" to i64");
        String r=op("srem i32 "+u+", "+k);
        String b=op("zext i32 "+r+" to i64");
        String c=op("sub i64 "+k+", "+b);
        String whole=op("mul i64 "+a+", "+(k-1));
        String tail=op("mul i64 "+b+", "+c);
        String twice=op("sub i64 "+whole+", "+tail);
        return op("lshr i64 "+twice+", 1");
    }

    private String offset(int pos) {
        String i=current.get(l.index());
        return pos==0?i:op("add i32 "+i+", "+pos);
    }

    private String addSaw(String x,Part saw,int pos,int n,boolean wide) {
        if (saw==null) return x;
        int k=periods.get(saw.value);
        String effect;
        if (n==1) {
            effect=op("srem i32 "+offset(pos)+", "+k);
        } else {
            String lo=prefix(offset(pos),k),hi=prefix(offset(pos+n),k);
            effect=op("sub i64 "+hi+", "+lo);
            if (!wide) effect=op("trunc i64 "+effect+" to i32");
        }
        return op((saw.sign>0?"add ":"sub ")+(wide?"i64 ":"i32 ")+x+", "+effect);
    }

    private void check(String value,int bound) {
        String moved=op("add i32 "+value+", "+bound);
        String ok=op("icmp ule i32 "+moved+", "+(int)(2L*bound));
        valid=valid==null?ok:op("and i1 "+valid+", "+ok);
    }

    private void idle(int pos,int n) {
        if (n==0) return;
        Map<String,String> memo=new HashMap<>();
        for (Sum s:sums) {
            String x=current.get(s.name),delta="0";
            for (Part part:s.terms)
                delta=op((part.sign>0?"add":"sub")+" i32 "+delta+", "+evaluate(part.value,memo));
            if (pos!=0 && s.slope!=0) delta=op("add i32 "+delta+", "+(pos*s.slope));
            int change=(n-1)*s.slope;
            long series=(long)n*change/2;
            String after;
            if (s.modulus==0 || n==1) {
                if (n>1) delta=op("mul i32 "+delta+", "+n);
                if (series!=0) delta=op("add i32 "+delta+", "+(int)series);
                delta=addSaw(delta,s.saw,pos,n,false);
                after=op("add i32 "+x+", "+delta);
                if (s.modulus!=0) after=op("srem i32 "+after+", "+s.modulus);
            } else {
                int room=Integer.MAX_VALUE-(s.modulus-1);
                long reciprocal=Long.divideUnsigned(-1L,s.modulus)+1;
                long error=reciprocal*s.modulus;
                long limit=error==0?0:(Long.MAX_VALUE/error-(s.modulus-1))/n;
                boolean direct=limit>=Math.min(room,262144);
                int bound=direct?(int)Math.min(room,limit):room;
                check(delta,bound);
                if (s.saw!=null) change=s.saw.sign*(periods.get(s.saw.value)-1);
                if (change!=0) {
                    String last=op("add i32 "+delta+", "+change);
                    check(last,bound);
                    String diff=op("xor i32 "+delta+", "+last);
                    String monotone=op("icmp sge i32 "+diff+", 0");
                    valid=op("and i1 "+valid+", "+monotone);
                }
                String a=op("sext i32 "+x+" to i64");
                String b=op("sext i32 "+delta+" to i64");
                String net=op("mul i64 "+b+", "+n);
                if (series!=0) net=op("add i64 "+net+", "+series);
                net=addSaw(net,s.saw,pos,n,true);
                String total=op("add i64 "+a+", "+net);
                if (direct) {
                    String low=op("mul i64 "+total+", "+reciprocal);
                    String frac=op("zext i64 "+low+" to i128");
                    String wide=op("mul i128 "+frac+", "+s.modulus);
                    String high=op("lshr i128 "+wide+", 64");
                    String rem=op("trunc i128 "+high+" to i32");
                    String neg=op("icmp slt i64 "+total+", 0");
                    String bias=op("select i1 "+neg+", i32 "+(1-s.modulus)+", i32 0");
                    after=op("add i32 "+rem+", "+bias);
                } else {
                    String r=op("srem i64 "+total+", "+s.modulus);
                    after=op("trunc i64 "+r+" to i32");
                }
            }
            current.put(s.name,after);
        }
    }

    private void event(int offset) {
        int phase=(int)(((long)first+offset)%period);
        Map<String,String> rename=new HashMap<>(current);
        if (offset!=0) rename.put(l.index(),op("add i32 "+current.get(l.index())+", "+offset));
        rename.put(l.condition(),"true");
        for (var e:defs.entrySet()) {
            String key=e.getKey();
            if (key.equals(remainder)) rename.put(key,Integer.toString(phase));
            else if (tests.containsKey(key)) {
                Test t=tests.get(key);
                rename.put(key,Boolean.toString((phase==t.phase)==t.equality));
            } else {
                Matcher m=PICK.matcher(e.getValue());
                if (m.matches() && tests.containsKey(m.group(1))) {
                    String value=m.group("true".equals(rename.get(m.group(1)))?2:3);
                    rename.put(key,rename.getOrDefault(value,value));
                } else rename.put(key,op(renameValues(e.getValue(),rename)));
            }
        }
        for (String name:l.initial().keySet()) if (!name.equals(l.index())) {
            if (combineFirst && !held.containsKey(name)) continue;
            String next=l.next().get(name);
            current.put(name,rename.getOrDefault(next,next));
        }
    }

    boolean emit(Map<String,BasicBlock> blocks,BasicBlock fallback) {
        Integer start=constant(l.start()),end=constant(l.limit());
        if (start==null || start<0 || l.initial().size()<2 || l.initial().size()>8
                || l.initial().containsValue("undef") || l.limit().equals("undef") || l.instructions().size()>60)
            return false;
        first=start;
        if (!gather() || (end!=null && end<first+period)) return false;
        BasicBlock group=new BasicBlock("p6events"+ir.fresh().substring(6));
        for (String k:l.initial().keySet()) current.put(k,ir.fresh());
        Map<String,String> before=new LinkedHashMap<>(current);
        int pos=0;
        for (int k:events) {
            idle(pos,k-pos);
            event(k);
            pos=combineFirst?k:k+1;
        }
        idle(pos,period-pos);
        String next=op("add i32 "+before.get(l.index())+", "+period);
        current.put(l.index(),next);
        List<String> pre=l.before().lines;
        pre.remove(pre.size()-1);
        String go=ir.emit(pre,"icmp sge i32 "+l.limit()+", "+(first+period));
        for (Sum s:sums) if (s.modulus!=0) {
            int bound=s.modulus-1;
            String x=ir.emit(pre,"add i32 "+l.initial().get(s.name)+", "+bound);
            String ok=ir.emit(pre,"icmp ule i32 "+x+", "+(int)(2L*bound));
            go=ir.emit(pre,"and i1 "+go+", "+ok);
        }
        String last=ir.emit(pre,"sub i32 "+l.limit()+", "+period);
        pre.add("br i1 "+go+", label %"+group.name+", label %"+fallback.name);
        if (valid!=null && sums.stream().anyMatch(s->(s.slope!=0 || s.saw!=null) && s.modulus!=0)) {
            replay(blocks,group,before,next,last,fallback);
            return true;
        }
        int j=0;
        for (String k:l.initial().keySet()) {
            String old=before.get(k),value=current.get(k);
            group.lines.add(old+" = phi i32 [ "+l.initial().get(k)+", %"+l.before().name+" ], [ "+value+", %"+group.name+" ]");
            if (valid!=null) value=op("select i1 "+valid+", i32 "+value+", i32 "+old);
            fallback.lines.set(j,fallback.lines.get(j)+", [ "+value+", %"+group.name+" ]");
            j++;
        }
        String more=op("icmp sle i32 "+next+", "+last);
        if (valid!=null) more=op("and i1 "+valid+", "+more);
        group.lines.addAll(code);
        group.lines.add("br i1 "+more+", label %"+group.name+", label %"+fallback.name);
        blocks.put(group.name,group);
        return true;
    }

    private void replay(Map<String,BasicBlock> blocks,BasicBlock group,Map<String,String> before,
                        String end,String last,BasicBlock fallback) {
        String id=group.name.substring(8);
        BasicBlock scalar=new BasicBlock("p6phaseagain"+id), join=new BasicBlock("p6joinphase"+id);
        Map<String,String> step=new HashMap<>();
        step.put(l.condition(),"true");
        for (String k:before.keySet()) step.put(k,ir.fresh());
        for (String k:defs.keySet()) step.put(k,ir.fresh());
        int row=0;
        for (String k:before.keySet()) {
            String after=k.equals(l.index())?end:ir.fresh();
            String orig=l.next().get(k),slow=step.getOrDefault(orig,orig);
            group.lines.add(before.get(k)+" = phi i32 [ "+l.initial().get(k)+", %"+l.before().name+
                    " ], [ "+after+", %"+join.name+" ]");
            scalar.lines.add(step.get(k)+" = phi i32 [ "+before.get(k)+", %"+group.name+
                    " ], [ "+slow+", %"+scalar.name+" ]");
            if (!k.equals(l.index()))
                join.lines.add(after+" = phi i32 [ "+current.get(k)+", %"+group.name+
                        " ], [ "+slow+", %"+scalar.name+" ]");
            fallback.lines.set(row,fallback.lines.get(row)+", [ "+after+", %"+join.name+" ]");
            row++;
        }
        group.lines.addAll(code);
        group.lines.add("br i1 "+valid+", label %"+join.name+", label %"+scalar.name);
        for (var e:defs.entrySet())
            scalar.lines.add(step.get(e.getKey())+" = "+renameValues(e.getValue(),step));
        String again=ir.emit(scalar.lines,"icmp ne i32 "+step.get(l.next().get(l.index()))+", "+end);
        scalar.lines.add("br i1 "+again+", label %"+scalar.name+", label %"+join.name);
        String more=ir.emit(join.lines,"icmp sle i32 "+end+", "+last);
        join.lines.add("br i1 "+more+", label %"+group.name+", label %"+fallback.name);
        for (BasicBlock b:List.of(group,scalar,join)) blocks.put(b.name,b);
    }
}
