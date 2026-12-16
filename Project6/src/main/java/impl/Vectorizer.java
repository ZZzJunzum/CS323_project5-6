package impl;

import java.util.*;
import java.util.regex.*;
import static impl.IR.*;

// Use groups of four i32 lanes. A failed range or dependence check keeps the scalar path.
final class Vectorizer {
    private final Optimizer ir;
    Vectorizer(Optimizer ir) { this.ir = ir; }

    private record Distance(long amount, String variable, boolean subtract) {}
    private record Access(String base, Distance offset) {}

    String splat(List<String> lines, String value) {
        if (constant(value)!=null)
            return "<i32 " + String.join(", i32 ",Collections.nCopies(4,value)) + ">";
        String first = ir.emit(lines,"insertelement " + V4 + " poison, i32 " + value + ", i32 0");
        return ir.emit(lines,"shufflevector " + V4 + " " + first + ", " + V4 + " poison, <4 x i32> zeroinitializer");
    }

    private String extremum(Loop loop, String name, String rhs) {
        Matcher choice=CHOICE.matcher(rhs);
        if (!choice.matches()) return null;
        String cmp=choice.group(1), yes=choice.group(2), no=choice.group(3);
        if (yes.equals(no) || !(yes.equals(name) || no.equals(name))) return null;
        String predicate=null;
        int uses=0;
        for (String line:loop.instructions()) {
            Matcher tokens=REGISTER.matcher(line);
            while (tokens.find()) if (tokens.group().equals(cmp)) uses++;
            if (!line.startsWith(cmp+" = ")) continue;
            Matcher op=COMPARE.matcher(line.substring(line.indexOf(" = ")+3));
            if (!op.matches() || !op.group(1).startsWith("s")) return null;
            boolean smaller=op.group(1).startsWith("sl");
            if (op.group(2).equals(no) && op.group(3).equals(yes)) smaller=!smaller;
            else if (!op.group(2).equals(yes) || !op.group(3).equals(no)) return null;
            predicate=smaller?"slt":"sgt";
        }
        return uses==2 ? predicate : null;
    }

    Winner indexedExtremum(Loop l,boolean reverse) {
        if (l.initial().size()!=3 || l.initial().containsValue("undef")) return null;
        Map<String,String> defs=new LinkedHashMap<>();
        Map<String,Integer> uses=new LinkedHashMap<>();
        for (String line:l.instructions()) {
            int eq=line.indexOf(" = ");
            String rhs=eq<0?line:line.substring(eq+3);
            if (eq>=0) defs.put(line.substring(0,eq),rhs);
            Matcher m=REGISTER.matcher(rhs);
            while (m.find()) uses.merge(m.group(),1,Integer::sum);
        }
        String value=null, position=null;
        for (String name:l.initial().keySet()) if (!name.equals(l.index())) {
            if (uses.containsKey(l.next().get(name))) return null;
            if (uses.getOrDefault(name,0)==2) value=name;
            if (uses.getOrDefault(name,0)==1) position=name;
        }
        if (value==null || position==null) return null;
        Matcher a=CHOICE.matcher(defs.getOrDefault(l.next().get(value),""));
        Matcher b=CHOICE.matcher(defs.getOrDefault(l.next().get(position),""));
        if (!a.matches() || !b.matches() || !a.group(1).equals(b.group(1)) || uses.get(a.group(1))!=2) return null;
        boolean chooseTrue=a.group(3).equals(value);
        String candidate=a.group(chooseTrue?2:3);
        if (!a.group(chooseTrue?3:2).equals(value) || !b.group(chooseTrue?3:2).equals(position)
                || !b.group(chooseTrue?2:3).equals(l.index())) return null;
        Matcher cmp=COMPARE.matcher(defs.getOrDefault(a.group(1),""));
        if (!cmp.matches() || !cmp.group(1).startsWith("s")) return null;
        boolean left=cmp.group(2).equals(candidate);
        if (!cmp.group(left?2:3).equals(candidate) || !cmp.group(left?3:2).equals(value)) return null;
        boolean smaller=cmp.group(1).startsWith("sl") ^ !left ^ !chooseTrue;
        boolean last=cmp.group(1).endsWith("e")==chooseTrue;
        Integer start=constant(l.start());
        if (last && start!=null && start==(reverse?Integer.MAX_VALUE:Integer.MIN_VALUE)) return null;
        return new Winner(value,position,smaller?"slt":"sgt",last,candidate);
    }

    private void joinWinners(List<String> out,Winner w,boolean reverse,Map<String,String> a,Map<String,String> b) {
        String left=a.get(w.value()), right=b.get(w.value()), lp=a.get(w.position()), rp=b.get(w.position());
        String better=ir.emit(out,"icmp "+w.predicate()+" "+V4+" "+left+", "+right);
        String same=ir.emit(out,"icmp eq "+V4+" "+left+", "+right);
        String first=ir.emit(out,"icmp "+(reverse!=w.last()?"sgt":"slt")+" "+V4+" "+lp+", "+rp);
        String tie=ir.emit(out,"and <4 x i1> "+same+", "+first);
        String take=ir.emit(out,"or <4 x i1> "+better+", "+tie);
        a.put(w.value(),ir.emit(out,"select <4 x i1> "+take+", "+V4+" "+left+", "+V4+" "+right));
        a.put(w.position(),ir.emit(out,"select <4 x i1> "+take+", "+V4+" "+lp+", "+V4+" "+rp));
    }

    private void combineWinner(List<String> out,Loop l,Winner w,boolean reverse,
                               Map<String,String> sums,Map<String,String> tail) {
        for (String shuffle:List.of("<i32 2, i32 3, i32 0, i32 1>","<i32 1, i32 0, i32 3, i32 2>")) {
            Map<String,String> pair=new LinkedHashMap<>();
            for (String name:List.of(w.value(),w.position()))
                pair.put(name,ir.emit(out,"shufflevector "+V4+" "+sums.get(name)+", "+V4+" poison, "+V4+" "+shuffle));
            joinWinners(out,w,reverse,sums,pair);
        }
        String value=ir.emit(out,"extractelement "+V4+" "+sums.get(w.value())+", i32 0");
        String position=ir.emit(out,"extractelement "+V4+" "+sums.get(w.position())+", i32 0");
        if (w.last()) {
            String none=ir.emit(out,"icmp eq i32 "+position+", "+w.startPosition(l,reverse));
            position=ir.emit(out,"select i1 "+none+", i32 "+l.initial().get(w.position())+", i32 "+position);
        }
        tail.put(w.value(),value);
        tail.put(w.position(),position);
    }

    final class VectorPack {
        final Loop loop;
        final List<String> instructions;
        final Map<String,Access> addresses = new LinkedHashMap<>();
        final Set<String> stores = new LinkedHashSet<>();
        private record MemoryOp(Access at,boolean write) {}
        final List<MemoryOp> sequence=new ArrayList<>();
        final Map<String,String> broadcasts = new LinkedHashMap<>();
        final Map<String,String> inverseDivisors=new LinkedHashMap<>();
        final Map<String,String> laneQuotients=new LinkedHashMap<>();
        final Map<String,Span> spans = new LinkedHashMap<>();
        final Set<String> local = new HashSet<>();
        final Map<String,Distance> offsets = new LinkedHashMap<>();
        final Map<Distance,String> displacements=new LinkedHashMap<>();
        final Map<Access,String> pointers=new LinkedHashMap<>();
        final Set<String> guards=new LinkedHashSet<>();
        boolean reverse, allowGuards;
        final List<String> setup = new ArrayList<>(), lines = new ArrayList<>();
        final Map<String,String> values = new LinkedHashMap<>();
        Map<String,String> prepared=Map.of();
        String origin, vectorOrigin;
        int position;

        VectorPack(Loop loop) {
            this.loop = loop;
            BasicBlock plan=new BasicBlock(loop.body().name);
            plan.lines.addAll(loop.instructions());
            if (plan.lines.stream().anyMatch(s->s.contains(" = srem i32 "))) ir.math.remainderTests(List.of(plan));
            instructions=plan.lines;
            local.addAll(loop.initial().keySet());
            local.add(loop.condition());
            offsets.put(loop.index(),new Distance(0,null,false));
            Integer first=constant(loop.start()), last=constant(loop.limit());
            if (first!=null && last!=null && last!=Integer.MIN_VALUE && last!=Integer.MAX_VALUE)
                spans.put(loop.index(),new Span(Math.min(first,last),Math.max(first,last)));
            for (String line : instructions) {
                int at=line.indexOf(" = ");
                if (at<0) continue;
                String name=line.substring(0,at);
                local.add(name);
                Span stored=ir.privateLoads.get(name);
                spans.put(name,stored!=null?stored:Span.infer(spans,line.substring(at+3)));
                Matcher op=BINARY.matcher(line.substring(at+3));
                if (!op.matches()) continue;
                Integer step=constant(op.group(3));
                if (op.group(2).equals(loop.index()) && (op.group(1).equals("add") || op.group(1).equals("sub"))) {
                    boolean sub=op.group(1).equals("sub");
                    if (step!=null) offsets.put(name,new Distance(sub?-step.longValue():step.longValue(),null,false));
                    else if (op.group(3).startsWith("%") && !local.contains(op.group(3)))
                        offsets.put(name,new Distance(0,op.group(3),sub));
                }
            }
        }

        String vector(String operand) {
            if (values.containsKey(operand)) return values.get(operand);
            if (operand.equals(loop.index())) {
                if (vectorOrigin==null) vectorOrigin=splat(lines,origin);
                String v=ir.emit(lines,"add "+V4+" "+vectorOrigin+", <i32 "+position+
                        ", i32 "+(position+1)+", i32 "+(position+2)+", i32 "+(position+3)+">");
                values.put(operand,v);
                return v;
            }
            if (local.contains(operand) || operand.equals("undef")) return null;
            return broadcasts.computeIfAbsent(operand,k->splat(setup,k));
        }

        String offset(Distance d) {
            return displacements.computeIfAbsent(d,key->{
                if (key.variable==null) return Long.toString(key.amount);
                String wide=ir.emit(setup,"sext i32 "+key.variable+" to i64");
                return key.subtract?ir.emit(setup,"sub i64 0, "+wide):wide;
            });
        }

        boolean checkOffsets(boolean inclusive) {
            for (Distance d:new LinkedHashSet<>(displacements.keySet())) {
                if (d.variable==null && d.amount==0) continue;
                if (inclusive) {
                    int edge=reverse?Integer.MIN_VALUE:Integer.MAX_VALUE;
                    Integer limit=constant(loop.limit());
                    if (limit==null) guards.add(ir.emit(setup,"icmp ne i32 "+loop.limit()+", "+edge));
                    else if (limit==edge) return false;
                }
                for (boolean lower:List.of(true,false)) {
                    if (d.variable==null && (lower?d.amount>=0:d.amount<=0)) continue;
                    boolean limit=lower==reverse;
                    String endpoint=limit?loop.limit():loop.start();
                    long delta=limit && !inclusive?(lower?1:-1):0;
                    Integer known=constant(endpoint);
                    long extreme=lower?Integer.MIN_VALUE:Integer.MAX_VALUE;
                    if (d.variable==null) {
                        long value=(known==null?extreme:known.longValue())+delta+d.amount;
                        if (lower?value>=extreme:value<=extreme) continue;
                        if (known!=null) return false;
                    }
                    String bound=ir.emit(setup,"sext i32 "+endpoint+" to i64");
                    String sum=ir.emit(setup,"add i64 "+bound+", "+offset(d));
                    guards.add(ir.emit(setup,"icmp "+(lower?"sge":"sle")+" i64 "+sum+", "+(extreme-delta)));
                }
            }
            return true;
        }

        String address(Access a) {
            return pointers.computeIfAbsent(a,key->{
                String start=ir.emit(setup,"getelementptr i32, ptr "+key.base+", i64 "+offset(key.offset));
                return ir.emit(setup,"ptrtoint ptr "+start+" to i64");
            });
        }

        boolean legalMemory(MemoryFlow memory) {
            for (int i=0;i<sequence.size();i++) for (int j=0;j<i;j++) {
                MemoryOp a=sequence.get(j), b=sequence.get(i);
                if (!(a.write || b.write) || !a.at.base.equals(b.at.base)
                        || a.at.offset.variable!=null || b.at.offset.variable!=null) continue;
                long gap=(reverse?-1:1)*(b.at.offset.amount-a.at.offset.amount);
                if (gap>0 && gap<4) return false;
            }
            Set<Access> unique=new LinkedHashSet<>(addresses.values());
            for (String dest:stores) {
                Access w=addresses.get(dest);
                for (Access a:unique) {
                    if (w.equals(a)) continue;
                    if (w.base.equals(a.base) && w.offset.variable==null && a.offset.variable==null) continue;
                    if (!memory.root(w.base).equals(memory.root(a.base)) && memory.separate(w.base,a.base)) continue;
                    String diff=ir.emit(setup,"sub i64 "+address(w)+", "+address(a));
                    String biased=ir.emit(setup,"add i64 "+diff+", 15");
                    String apart=ir.emit(setup,"icmp uge i64 "+biased+", 31");
                    String equal=ir.emit(setup,"icmp eq i64 "+diff+", 0");
                    guards.add(ir.emit(setup,"or i1 "+apart+", "+equal));
                }
            }
            return guards.size()<=12;
        }

        String varyingDivision(String x,String y,boolean rem,Span numerator) {
            String a=vector(x), b=vector(y);
            if (a==null || b==null) return null;
            boolean small=numerator.magnitude()<=(1<<20);
            String ty=small?"<4 x float>":"<4 x double>";
            String pair=ty+" "+a+","+b;
            String whole=laneQuotients.get(pair);
            if (whole==null) {
                whole=vectorQuotient(a,b,y,ty,small);
                laneQuotients.put(pair,whole);
            }
            if (!rem) return whole;
            String product=ir.emit(lines,"mul "+V4+" "+whole+", "+b);
            return ir.emit(lines,"sub "+V4+" "+a+", "+product);
        }

        private String vectorQuotient(String a,String b,String y,String ty,boolean small) {
            String u=ir.emit(lines,"sitofp "+V4+" "+a+" to "+ty);
            String q;
            if (!local.contains(y) && !prepared.containsKey(y) && y.startsWith("%")) {
                String inv=inverseDivisors.computeIfAbsent(ty+y,k->{
                    String c=ir.math.adjustedReciprocal(setup,y,small);
                    String lane=ir.emit(setup,"insertelement "+ty+" poison, "+(small?"float ":"double ")+c+", i32 0");
                    return ir.emit(setup,"shufflevector "+ty+" "+lane+", "+ty+" poison, "+V4+" zeroinitializer");
                });
                q=ir.emit(lines,"fmul "+ty+" "+u+", "+inv);
            } else {
                String v=ir.emit(lines,"sitofp "+V4+" "+b+" to "+ty);
                q=ir.emit(lines,"fdiv "+ty+" "+u+", "+v);
            }
            return ir.emit(lines,"fptosi "+ty+" "+q+" to "+V4);
        }

        String division(String x, int divisor, boolean rem, boolean nonnegative,Span span) {
            if (rem && divisor<0) divisor=-divisor;
            if (x==null || divisor<=0) return null;
            if (span.magnitude()<divisor) return rem?x:"zeroinitializer";
            if (span.lo()>=0) nonnegative=true;
            if (divisor==1) return rem?"zeroinitializer":x;
            String quotient;
            if (rem && span.magnitude()<2L*divisor && (!nonnegative || (divisor & (divisor-1))!=0)) {
                String d=vector(Integer.toString(divisor)), r=x;
                if (!nonnegative && span.lo()<=-divisor) {
                    String low=ir.emit(lines,"icmp slt "+V4+" "+x+", "+vector(Integer.toString(1-divisor)));
                    String mask=ir.emit(lines,"sext <4 x i1> "+low+" to "+V4);
                    String correction=ir.emit(lines,"and "+V4+" "+mask+", "+d);
                    r=ir.emit(lines,"add "+V4+" "+r+", "+correction);
                }
                if (span.hi()>=divisor) {
                    String high=ir.emit(lines,"icmp sgt "+V4+" "+x+", "+vector(Integer.toString(divisor-1)));
                    String mask=ir.emit(lines,"sext <4 x i1> "+high+" to "+V4);
                    String correction=ir.emit(lines,"and "+V4+" "+mask+", "+d);
                    r=ir.emit(lines,"sub "+V4+" "+r+", "+correction);
                }
                return r;
            }
            if ((divisor & (divisor-1))==0) {
                String shift=vector(Integer.toString(Integer.numberOfTrailingZeros(divisor)));
                String mask=vector(Integer.toString(divisor-1));
                if (nonnegative)
                    return ir.emit(lines,(rem?"and ":"lshr ")+V4+" "+x+", "+(rem?mask:shift));
                String sign=ir.emit(lines,"ashr "+V4+" "+x+", "+vector("31"));
                String bias=ir.emit(lines,"and "+V4+" "+sign+", "+mask);
                String biased=ir.emit(lines,"add "+V4+" "+x+", "+bias);
                if (rem) {
                    String residue=ir.emit(lines,"and "+V4+" "+biased+", "+mask);
                    return ir.emit(lines,"sub "+V4+" "+residue+", "+bias);
                }
                return ir.emit(lines,"ashr "+V4+" "+biased+", "+shift);
            }
            boolean small=span.magnitude()<=(1<<20);
            String scalar=small?"float":"double", type="<4 x "+scalar+">";
            double adjusted=small?(double)Math.nextUp(1.0f/divisor):Math.nextUp(1.0/divisor);
            long bits=Double.doubleToRawLongBits(adjusted);
            String k=scalar+" 0x"+Long.toHexString(bits);
            String reciprocal="<"+String.join(", ",Collections.nCopies(4,k))+">";
            String wide=ir.emit(lines,"sitofp "+V4+" "+x+" to "+type);
            String scaled=ir.emit(lines,"fmul "+type+" "+wide+", "+reciprocal);
            quotient=ir.emit(lines,"fptosi "+type+" "+scaled+" to "+V4);
            if (!rem) return quotient;
            String prod=constantProduct(quotient,divisor);
            return ir.emit(lines,"sub "+V4+" "+x+", "+prod);
        }

        String prefixState, prefixRule;

        void boundPrefix() {
            if (prefixState==null || !(prefixRule.equals("sgt") || prefixRule.equals("slt"))) return;
            boolean maximum=prefixRule.equals("sgt"), active=false, benefit=false;
            String update=loop.next().get(prefixState), seed=loop.initial().get(prefixState);
            Map<String,Span> candidate=new LinkedHashMap<>(spans);
            int bound=1<<18;
            for (String line:instructions) {
                int eq=line.indexOf(" = ");
                if (eq<0) continue;
                String name=line.substring(0,eq), rhs=line.substring(eq+3);
                if (name.equals(update)) {
                    Matcher choice=CHOICE.matcher(rhs);
                    if (!choice.matches()) return;
                    String value=choice.group(choice.group(2).equals(prefixState)?3:2);
                    Span term=Span.get(spans,value);
                    if (term.magnitude()>bound) return;
                    candidate.put(name,maximum?new Span(term.lo(),bound):new Span(-bound,term.hi()));
                    active=true;
                } else if (active) {
                    Matcher op=BINARY.matcher(rhs);
                    if (op.matches() && (op.group(1).equals("srem") || op.group(1).equals("sdiv"))
                            && Span.get(spans,op.group(2)).magnitude()>(1<<20)
                            && Span.get(candidate,op.group(2)).magnitude()<=(1<<20)) benefit=true;
                    if (!ir.privateLoads.containsKey(name)) candidate.put(name,Span.infer(candidate,rhs));
                }
            }
            if (!benefit) return;
            Integer initial=constant(seed);
            if (initial==null) guards.add(ir.emit(setup,"icmp "+(maximum?"sle":"sge")
                    +" i32 "+seed+", "+(maximum?bound:-bound)));
            else if (maximum?initial>bound:initial< -bound) return;
            spans.putAll(candidate);
        }

        private String combinePrefix(String op,String a,String b) {
            if (op.equals("add") || op.equals("sub")) return ir.emit(lines,op+" "+V4+" "+a+", "+b);
            String take=ir.emit(lines,"icmp "+op+" "+V4+" "+a+", "+b);
            return ir.emit(lines,"select <4 x i1> "+take+", "+V4+" "+a+", "+V4+" "+b);
        }

        private String prefixValue(String rhs) {
            String op=prefixRule;
            boolean additive=op.equals("add") || op.equals("sub");
            Matcher update=(additive?BINARY:CHOICE).matcher(rhs);
            if (!update.matches()) return null;
            String term=vector(update.group(update.group(2).equals(prefixState)?3:2));
            if (term==null) return null;
            String operand=term;
            for (int distance:List.of(1,2)) {
                List<String> shift=new ArrayList<>();
                for (int j=0;j<4;j++) {
                    int k=reverse?j+distance:j-distance;
                    if (k<0 || k>3) k=additive?4:(reverse?3:0);
                    shift.add("i32 "+k);
                }
                String moved=ir.emit(lines,"shufflevector "+V4+" "+term+", "+V4+
                        " zeroinitializer, "+V4+" <"+String.join(", ",shift)+">");
                term=combinePrefix(additive?"add":op,term,moved);
            }
            String lane=reverse?"zeroinitializer":"<i32 3, i32 3, i32 3, i32 3>";
            String prior=ir.emit(lines,"shufflevector "+V4+" "+values.get(prefixState)+", "+V4+
                    " poison, "+V4+" "+lane);
            String result=combinePrefix(op,prior,term);

            return result;
        }

        String mask(String operand) {
            if (operand.equals("false")) return "zeroinitializer";
            if (operand.equals("true")) return "<i1 true, i1 true, i1 true, i1 true>";
            return values.get(operand);
        }

        String constantProduct(String x,int multiplier) {
            List<Integer> positive=new ArrayList<>(), negative=new ArrayList<>();
            long rest=multiplier;
            for (int bit=0;rest>0;bit++,rest>>>=1) {
                if ((rest&1)==0) continue;
                if ((rest&3)==3) {negative.add(bit);rest++;}
                else positive.add(bit);
            }
            if (multiplier<=3 || positive.size()+negative.size()>4)
                return ir.emit(lines,"mul "+V4+" "+x+", "+vector(Integer.toString(multiplier)));
            String acc=null;
            for (List<Integer> group:List.of(positive,negative)) for (int bit:group) {
                String part=bit==0?x:ir.emit(lines,"shl "+V4+" "+x+", "+vector(Integer.toString(bit)));
                acc=acc==null?part:ir.emit(lines,(group==positive?"add ":"sub ")+V4+" "+acc+", "+part);
            }
            return acc;
        }

        boolean emitPack(String iv, int lane, Map<String,String> sums, boolean positiveIndex) {
            if (lane==0) origin=iv;
            position=reverse?-lane:lane;
            values.clear();
            laneQuotients.clear();
            values.putAll(sums);
            values.putAll(prepared);
            for (String line:instructions) {
                int at=line.indexOf(" = ");
                String dst=at<0 ? null : line.substring(0,at);
                String rhs=at<0 ? line : line.substring(at+3);
                Matcher gep=ARRAY_GEP.matcher(rhs), load=VECTOR_LOAD.matcher(rhs), store=VECTOR_STORE.matcher(rhs);
                Matcher op=BINARY.matcher(rhs);
                Matcher compare=COMPARE.matcher(rhs), choice=CHOICE.matcher(rhs), extend=EXTEND.matcher(rhs);
                Matcher logic=LOGIC.matcher(rhs);
                if (!compare.matches()) compare=VEC_UNSIGNED.matcher(rhs);
                if (!op.matches()) op=VEC_BIT.matcher(rhs);
                if (prefixState!=null && loop.next().get(prefixState).equals(dst)) {
                    String scan=prefixValue(rhs);
                    if (scan==null) return false;
                    values.put(dst,scan);
                    continue;
                }
                if (gep.matches()) {
                    String base=gep.group(2);
                    Distance delta=offsets.get(gep.group(3));
                    if (delta==null || local.contains(base)) return false;
                    if (!allowGuards) {
                        Integer begin=constant(loop.start()), end=constant(loop.limit());
                        if (delta.variable!=null || (reverse && delta.amount!=0)) return false;
                        if (delta.amount<0 && (begin==null || begin+delta.amount<Integer.MIN_VALUE)) return false;
                        if (delta.amount>1 && (end==null || end-1L+delta.amount>Integer.MAX_VALUE)) return false;
                    }
                    addresses.put(dst,new Access(base,delta));
                    String ptr=ir.emit(lines,"getelementptr " + gep.group(1) + ", ptr " + base + ", i32 0, i32 " + origin);
                    String distance=offset(delta);
                    if (delta.variable!=null)
                        ptr=ir.emit(lines,"getelementptr i32, ptr "+ptr+", i64 "+distance);
                    if (position+delta.amount!=0)
                        ptr=ir.emit(lines,"getelementptr i32, ptr "+ptr+", i64 "+(position+delta.amount));
                    values.put(dst,ptr);
                } else if (load.matches() && addresses.containsKey(load.group(1))) {
                    if (lane==0) sequence.add(new MemoryOp(addresses.get(load.group(1)),false));
                    values.put(dst,ir.emit(lines,"load " + V4 + ", ptr " + values.get(load.group(1)) + ", align 4"));
                } else if (store.matches() && addresses.containsKey(store.group(2))) {
                    String value=vector(store.group(1));
                    if (value==null) return false;
                    stores.add(store.group(2));
                    if (lane==0) sequence.add(new MemoryOp(addresses.get(store.group(2)),true));
                    lines.add("store " + V4 + " " + value + ", ptr " + values.get(store.group(2)) + ", align 4");
                } else if (compare.matches()) {
                    String a=vector(compare.group(2)), b=vector(compare.group(3));
                    if (a==null || b==null) return false;
                    values.put(dst,ir.emit(lines,"icmp "+compare.group(1)+" "+V4+" "+a+", "+b));
                } else if (choice.matches()) {
                    String c=values.get(choice.group(1)), a=vector(choice.group(2)), b=vector(choice.group(3));
                    if (c==null || a==null || b==null) return false;
                    values.put(dst,ir.emit(lines,"select <4 x i1> "+c+", "+V4+" "+a+", "+V4+" "+b));
                } else if (logic.matches()) {
                    String c=values.get(logic.group(1)), a=mask(logic.group(2)), b=mask(logic.group(3));
                    if (c==null || a==null || b==null) return false;
                    values.put(dst,ir.emit(lines,"select <4 x i1> "+c+", <4 x i1> "+a+", <4 x i1> "+b));
                } else if (extend.matches()) {
                    String c=values.get(extend.group(1));
                    if (c==null) return false;
                    values.put(dst,ir.emit(lines,"zext <4 x i1> "+c+" to "+V4));
                } else if (op.matches() && (op.group(1).equals("srem") || op.group(1).equals("sdiv"))) {
                    Integer d=constant(op.group(3));
                    String v=d==null?varyingDivision(op.group(2),op.group(3),op.group(1).equals("srem"),
                            Span.get(spans,op.group(2))):
                            division(vector(op.group(2)),d,op.group(1).equals("srem"),
                            positiveIndex && loop.index().equals(op.group(2)),Span.get(spans,op.group(2)));
                    if (v==null) return false;
                    values.put(dst,v);
                } else if (op.matches() && !op.group(1).startsWith("sd") && !op.group(1).equals("srem")) {
                    String a=vector(op.group(2)), b=vector(op.group(3));
                    if (a==null || b==null) return false;
                    Integer factor=constant(op.group(3));
                    if (op.group(1).equals("mul") && factor!=null && factor>1)
                        values.put(dst,constantProduct(a,factor));
                    else values.put(dst,ir.emit(lines,op.group(1)+" "+V4+" "+a+", "+b));
                } else return false;
            }
            for (String name:sums.keySet()) sums.put(name,values.get(loop.next().get(name)));
            return true;
        }
    }

    private VectorPack storePlan(Loop l,BasicBlock entry,boolean inclusive,boolean reverse) {
        if (ir.branches.discardSlots.isEmpty()) return new VectorPack(l);
        Map<String,Integer> sizes=new LinkedHashMap<>();
        int capacity=Integer.MAX_VALUE;
        BasicBlock copy=new BasicBlock(l.body().name);
        boolean changed=false;
        for (int j=0;j<l.instructions().size();j++) {
            String line=l.instructions().get(j);
            int eq=line.indexOf(" = ");
            if (eq>=0) {
                Matcher gep=ARRAY_GEP.matcher(line.substring(eq+3));
                if (gep.matches() && gep.group(3).equals(l.index())
                        && (gep.group(2).startsWith("@global.")
                        || entry.lines.contains(gep.group(2)+" = alloca "+gep.group(1)))) {
                    Integer size=constant(gep.group(1).substring(1,gep.group(1).indexOf(' ')));
                    if (size!=null && size>0) sizes.put(line.substring(0,eq),size);
                }
            }
            Matcher pick=POINTER_CHOICE.matcher(line);
            if (pick.matches() && j+1<l.instructions().size()) {
                boolean enabled=ir.branches.discardSlots.contains(pick.group(4));
                String p=pick.group(enabled?3:4);
                Matcher store=WRITE32.matcher(l.instructions().get(j+1));
                if (ir.branches.discardSlots.contains(pick.group(enabled?4:3)) && sizes.containsKey(p)
                        && store.matches() && store.group(2).equals(pick.group(1))) {
                    capacity=Math.min(capacity,sizes.get(p));
                    String old=ir.emit(copy.lines,"load i32, ptr "+p);
                    String update=store.group(1);
                    String result=ir.emit(copy.lines,"select i1 "+pick.group(2)+", i32 "
                            +(enabled?update:old)+", i32 "+(enabled?old:update));
                    copy.lines.add("store i32 "+result+", ptr "+p);
                    j++;
                    changed=true;
                    continue;
                }
            }
            copy.lines.add(line);
        }
        if (!changed) return new VectorPack(l);
        copy.lines.add(terminator(l.body()));
        VectorPack plan=new VectorPack(new Loop(l.before(),l.head(),copy,l.initial(),l.next(),l.index(),l.limit()));
        String low=reverse?l.limit():l.start(), high=reverse?l.start():l.limit();
        int min=reverse && !inclusive?-1:0, max=reverse || inclusive?capacity-1:capacity;
        if (constant(low)==null || constant(low)<min)
            plan.guards.add(ir.emit(plan.setup,"icmp sge i32 "+low+", "+min));
        if (constant(high)==null || constant(high)>max)
            plan.guards.add(ir.emit(plan.setup,"icmp sle i32 "+high+", "+max));
        return plan;
    }

    boolean shortReduction(Map<String,BasicBlock> blocks,Loop l,String sum) {
        if (!l.start().equals("0") || l.instructions().size()>10 || !l.limit().startsWith("%")) return false;
        int count=0;
        for (String line:l.before().lines) {
            if (!line.startsWith(l.limit()+" = ")) continue;
            Matcher rem=BINARY.matcher(line.substring(l.limit().length()+3));
            Integer d=rem.matches() && rem.group(1).equals("srem")?constant(rem.group(3)):null;
            if (d!=null && d>=5 && d<=33) count=d-1;
        }
        if (count==0) return false;
        int width=(count+3)&-4;
        boolean array=false;
        for (String line:l.instructions()) {
            int eq=line.indexOf(" = ");
            if (eq<0 || line.contains(" = call ")) return false;
            Matcher gep=ARRAY_GEP.matcher(line.substring(eq+3));
            if (!gep.matches()) continue;
            if (!gep.group(3).equals(l.index())) return false;
            String type=gep.group(1), base=gep.group(2);
            Integer size=constant(type.substring(1,type.indexOf(' ')));
            if (size==null || size<width || (!base.startsWith("@global.")
                    && !blocks.get("entry").lines.contains(base+" = alloca "+type))) return false;
            array=true;
        }
        if (!array) return false;
        Matcher link=COND.matcher(terminator(l.head()));
        if (!link.matches() || link.group(3).equals(l.body().name)) return false;
        VectorPack pack=new VectorPack(l);
        String bound=splat(pack.setup,l.limit());
        String total=null;
        for (int j=0;j<width;j+=4) {
            Map<String,String> partial=new LinkedHashMap<>();
            partial.put(sum,"zeroinitializer");
            if (!pack.emitPack("0",j,partial,true) || partial.get(sum)==null) return false;
            String lanes="<i32 "+j+", i32 "+(j+1)+", i32 "+(j+2)+", i32 "+(j+3)+">";
            String valid=ir.emit(pack.lines,"icmp slt "+V4+" "+lanes+", "+bound);
            String term=ir.emit(pack.lines,"select <4 x i1> "+valid+", "+V4+" "+partial.get(sum)+", "+V4+" zeroinitializer");
            total=total==null?term:ir.emit(pack.lines,"add "+V4+" "+total+", "+term);
        }
        String delta=horizontal(pack.lines,"add",total);
        pack.lines.add(sum+" = add i32 "+l.initial().get(sum)+", "+delta);
        String positive=ir.emit(pack.lines,"icmp sgt i32 "+l.limit()+", 0");
        pack.lines.add(l.index()+" = select i1 "+positive+", i32 "+l.limit()+", i32 0");
        pack.lines.add(l.head().lines.get(l.head().lines.size()-2));
        pack.lines.add("br label %"+link.group(3));
        l.head().lines=new ArrayList<>(pack.setup);
        l.head().lines.addAll(pack.lines);
        blocks.remove(l.body().name);
        return true;
    }

    boolean vectorizeChain(Map<String,BasicBlock> blocks,Loop l,boolean inclusive,boolean reverse) {
        if (l.initial().size()<2 || l.initial().size()>3 || l.instructions().size()>38) return false;
        Map<String,List<String>> users=new LinkedHashMap<>();
        for (String line:l.instructions()) {
            int eq=line.indexOf(" = ");
            Matcher use=REGISTER.matcher(eq<0?line:line.substring(eq+3));
            while (use.find()) users.computeIfAbsent(use.group(),k->new ArrayList<>()).add(line);
        }
        for (String seed:l.initial().keySet()) {
            if (seed.equals(l.index()) || l.next().containsValue(seed)) continue;
            String current=seed, target=l.next().get(seed);
            List<String> path=new ArrayList<>(), terms=new ArrayList<>();
            List<Boolean> subtract=new ArrayList<>();
            while (!current.equals(target) && !l.next().containsValue(current)) {
                List<String> uses=users.get(current);
                if (uses==null || uses.size()!=1) break;
                String line=uses.get(0);
                int at=line.indexOf(" = ");
                if (at<0) break;
                Matcher op=BINARY.matcher(line.substring(at+3));
                if (!op.matches() || !(op.group(1).equals("add") || op.group(1).equals("sub"))) break;
                boolean left=op.group(2).equals(current), sub=op.group(1).equals("sub");
                if (!left && (sub || !op.group(3).equals(current))) break;
                path.add(line);
                terms.add(op.group(left?3:2));
                subtract.add(sub);
                current=line.substring(0,at);
            }
            if (!current.equals(target) || path.size()<2) continue;
            List<String> original=l.body().lines;
            List<String> grouped=new ArrayList<>();
            for (String line:original) {
                if (!path.contains(line)) { grouped.add(line); continue; }
                if (!line.equals(path.get(path.size()-1))) continue;
                String term=terms.get(0);
                for (int i=1;i<terms.size();i++) {
                    String op=subtract.get(i).equals(subtract.get(0))?"add":"sub";
                    term=ir.emit(grouped,op+" i32 "+term+", "+terms.get(i));
                }
                grouped.add(target+" = "+(subtract.get(0)?"sub":"add")+" i32 "+seed+", "+term);
            }
            l.body().lines=grouped;
            if (vectorize(blocks,l,inclusive,reverse)) return true;
            l.body().lines=original;
        }
        return false;
    }

    // A store can change the broadcast value. Run scalar steps across the overlap and reload on each group.
    private boolean broadcastUpdate(Map<String,BasicBlock> blocks, Loop l) {
        if (l.initial().size()!=1 || l.instructions().size()>18) return false;
        if (l.instructions().stream().noneMatch(s->READ32.matcher(s).matches())) return false;
        VectorPack pack=new VectorPack(l);
        String fixed=null, read=null, store=null;
        for (String line:pack.instructions) {
            Matcher load=READ32.matcher(line), write=WRITE32.matcher(line);
            if (load.matches() && !pack.local.contains(load.group(2))) {
                if (fixed!=null || store!=null) return false;
                fixed=load.group(2);
                read=load.group(1);
            }
            if (write.matches()) {
                if (store!=null) return false;
                store=write.group(2);
            }
        }
        if (fixed==null || store==null) return false;
        String source=read;
        pack.instructions.removeIf(line->line.startsWith(source+" = "));
        String iv=ir.fresh();
        String loaded=ir.emit(pack.lines,"load i32, ptr "+fixed);
        pack.prepared=Map.of(read,splat(pack.lines,loaded));
        int width=16;
        pack.allowGuards=true;
        for (int pos=0;pos<width;pos+=4)
            if (!pack.emitPack(iv,pos,Map.of(),false)) return false;
        Access dest=pack.addresses.get(store);
        if (dest==null || dest.offset.variable!=null || dest.offset.amount!=0
                || !pack.checkOffsets(false) || !pack.legalMemory(new MemoryFlow(blocks.values()))) return false;

        BasicBlock check=new BasicBlock("p6check"+ir.nextOptimized++);
        BasicBlock scalar=new BasicBlock("p6one"+ir.nextOptimized++);
        BasicBlock fast=new BasicBlock("p6wide"+ir.nextOptimized++);
        BasicBlock latch=new BasicBlock("p6next"+ir.nextOptimized++);
        String limit=ir.emit(pack.setup,"sext i32 "+l.limit()+" to i64");
        String threshold=ir.emit(pack.setup,"sub i64 "+limit+", "+(width-1));
        String first=ir.emit(pack.setup,"sext i32 "+l.start()+" to i64");
        String enter=ir.emit(pack.setup,"icmp slt i64 "+first+", "+threshold);
        for (String guard:pack.guards) enter=ir.emit(pack.setup,"and i1 "+enter+", "+guard);
        String fixedAddress=ir.emit(pack.setup,"ptrtoint ptr "+fixed+" to i64");
        String next=ir.fresh();
        check.lines.add(iv+" = phi i32 [ "+l.start()+", %"+l.before().name+" ], [ "+next+", %"+latch.name+" ]");
        String base=ir.emit(check.lines,"getelementptr i32, ptr "+dest.base+", i32 "+iv);
        String address=ir.emit(check.lines,"ptrtoint ptr "+base+" to i64");
        String gap=ir.emit(check.lines,"sub i64 "+fixedAddress+", "+address);
        String overlaps=ir.emit(check.lines,"icmp ult i64 "+gap+", "+(4*width));
        check.lines.add("br i1 "+overlaps+", label %"+scalar.name+", label %"+fast.name);

        Map<String,String> names=new HashMap<>();
        names.put(l.index(),iv);
        names.put(l.condition(),"true");
        for (String line:l.instructions()) {
            int at=line.indexOf(" = ");
            if (at>=0) names.put(line.substring(0,at),ir.fresh());
            scalar.lines.add(renameValues(line,names));
        }
        String one=names.get(l.next().get(l.index()));
        scalar.lines.add("br label %"+latch.name);
        fast.lines.addAll(pack.lines);
        String many=ir.emit(fast.lines,"add i32 "+iv+", "+width);
        fast.lines.add("br label %"+latch.name);
        latch.lines.add(next+" = phi i32 [ "+one+", %"+scalar.name+" ], [ "+many+", %"+fast.name+" ]");
        String wide=ir.emit(latch.lines,"sext i32 "+next+" to i64");
        String more=ir.emit(latch.lines,"icmp slt i64 "+wide+", "+threshold);
        latch.lines.add("br i1 "+more+", label %"+check.name+", label %"+l.head().name);
        l.before().lines.remove(l.before().lines.size()-1);
        l.before().lines.addAll(pack.setup);
        l.before().lines.add("br i1 "+enter+", label %"+check.name+", label %"+l.head().name);
        l.head().lines.set(0,l.head().lines.get(0)+", [ "+next+", %"+latch.name+" ]");
        for (var block:List.of(check,scalar,fast,latch)) blocks.put(block.name,block);
        return true;
    }

    boolean vectorize(Map<String,BasicBlock> blocks, Loop l, boolean inclusive,boolean reverse) {
        if (l.initial().size()>3 || l.instructions().size()>38) return false;
        if (new HashSet<>(l.next().values()).size()!=l.next().size()) return false;
        int width=16;
        Integer start=constant(l.start()), end=constant(l.limit());
        long count=start==null || end==null?Long.MAX_VALUE:(reverse?(long)start-end:(long)end-start)+(inclusive?1:0);
        if (count<width) return false;
        if (!inclusive && !reverse && broadcastUpdate(blocks,l)) return true;

        Map<String,String> seeds=new LinkedHashMap<>(), extrema=new LinkedHashMap<>();
        Winner winner=indexedExtremum(l,reverse);

        boolean fixed=winner!=null && count<=48 && l.instructions().size()<=14
                && (!inclusive || end!=(reverse?Integer.MIN_VALUE:Integer.MAX_VALUE));
        if (fixed) width=((int)count/4)*4;
        String prefix=null, rule=null;
        for (String name:l.initial().keySet()) {
            if (name.equals(l.index())) continue;
            if (winner!=null && winner.includes(name)) {
                seeds.put(name,ir.fresh());
                continue;
            }
            int uses=0;
            boolean updated=false, observed=false;
            String operation=null;
            for (String line:l.instructions()) {
                Matcher m=REGISTER.matcher(line);
                while(m.find()) {
                    if (m.group().equals(name)) uses++;
                    if (m.group().equals(l.next().get(name)) && m.start()!=0) observed=true;
                }
                if (line.startsWith(l.next().get(name)+" = ")) {
                    String rhs=line.substring(line.indexOf(" = ")+3);
                    String kind=extremum(l,name,rhs);
                    if (kind!=null) {
                        extrema.put(name,kind);
                        operation=kind;
                        updated=true;
                        continue;
                    }
                    Matcher op=BINARY.matcher(rhs);
                    if (!op.matches() || !((op.group(1).equals("add") && (op.group(2).equals(name) || op.group(3).equals(name)))
                            || (op.group(1).equals("sub") && op.group(2).equals(name)))) return false;
                    operation=op.group(1);
                    updated=true;
                }
            }
            if (!updated || uses!=(extrema.containsKey(name)?2:1) || l.initial().containsKey(l.next().get(name))) return false;
            if (observed) {
                if (l.initial().size()!=2 || l.initial().get(name).equals("undef")) return false;
                prefix=name;
                rule=operation;
            }
            seeds.put(name,ir.fresh());
        }
        if (prefix==null && !reverse && !inclusive && seeds.size()==1 && extrema.isEmpty() && winner==null
                && shortReduction(blocks,l,seeds.keySet().iterator().next())) return true;
        if (winner==null && prefix==null && count>=32 && count!=Long.MAX_VALUE
                && l.instructions().size()>3 && l.instructions().size()<=18 && l.instructions().stream()
                    .noneMatch(s->s.contains(" = sdiv ") || s.contains(" = srem "))) {
            for (int candidate=32;candidate>=16;candidate-=4) {
                if (count%candidate<4) { width=candidate; break; }
            }
        }
        long finalIndex=count==Long.MAX_VALUE?0:(long)start+(reverse?-count:count);
        boolean countedStore=l.initial().size()==1 && count>=64 && count<=Integer.MAX_VALUE
                && finalIndex>=Integer.MIN_VALUE && finalIndex<=Integer.MAX_VALUE
                && l.instructions().size()<=16
                && l.instructions().stream().anyMatch(v->READ32.matcher(v).matches())
                && l.instructions().stream().anyMatch(v->WRITE32.matcher(v).matches())
                && l.instructions().stream().anyMatch(v->v.contains(" = srem i32 "));
        if (countedStore) {
            for (int w=16;w<=32;w+=4) if (count%w<count%width) width=w;
        }
        if (winner==null && prefix==null && count>=32 && l.instructions().size()<=18
                && l.instructions().stream().anyMatch(s->READ32.matcher(s).matches())
                && l.instructions().stream().noneMatch(s->s.contains(" = srem ") || s.contains(" = sdiv "))
                && (count==Long.MAX_VALUE || count%32<=count%width+4)) width=32;
        VectorPack pack=storePlan(l,blocks.get("entry"),inclusive,reverse);
        pack.prefixState=prefix;
        pack.prefixRule=rule;
        pack.boundPrefix();
        pack.allowGuards=true;
        pack.reverse=reverse;
        String iv=ir.fresh();
        Map<String,String> sums=new LinkedHashMap<>(seeds);
        Map<String,String> alternate=new LinkedHashMap<>();
        if (winner!=null) for (String name:seeds.keySet()) alternate.put(name,ir.fresh());
        Map<String,String> odd=new LinkedHashMap<>(alternate);
        for (int pos=0;pos<width;pos+=4) {
            String sub=reverse && pos==0 ? ir.emit(pack.lines,"add i32 "+iv+", -3") : iv;
            boolean positiveIndex=reverse?end!=null && end>=0:
                    start!=null && start>=0 && (!inclusive || (end!=null && end<Integer.MAX_VALUE));
            if (!pack.emitPack(sub,pos,winner!=null && pos%8==4?odd:sums,positiveIndex)) return false;
        }
        if ((pack.addresses.isEmpty() && sums.isEmpty()) || odd.containsValue(null)) return false;
        if (!pack.checkOffsets(inclusive) || !pack.legalMemory(new MemoryFlow(blocks.values())) || sums.containsValue(null)) return false;
        if (winner!=null && winner.last() && start==null)
            pack.guards.add(ir.emit(pack.setup,"icmp ne i32 "+l.start()+", "+winner.startPosition(l,reverse)));
        if (winner!=null && inclusive) {
            int extreme=reverse?Integer.MIN_VALUE:Integer.MAX_VALUE;
            if (end!=null && end==extreme) return false;
            if (end==null) pack.guards.add(ir.emit(pack.setup,"icmp ne i32 "+l.limit()+", "+extreme));
        }
        BasicBlock fast=new BasicBlock("p6vec"+ir.nextOptimized++), exit=new BasicBlock("p6end"+ir.nextOptimized++);
        String wide=ir.emit(pack.setup,"sext i32 "+l.limit()+" to i64");
        String threshold=ir.emit(pack.setup,(reverse?"add":"sub")+" i64 "+wide+", "+(width-(inclusive?2:1)));
        String first=ir.emit(pack.setup,"sext i32 "+l.start()+" to i64");
        String test=reverse?"icmp sgt i64 ":"icmp slt i64 ";
        String enter=ir.emit(pack.setup,test+first+", "+threshold);
        for (String safe:pack.guards) enter=ir.emit(pack.setup,"and i1 "+enter+", "+safe);
        String inc=ir.emit(pack.lines,"add i32 "+iv+", "+(reverse?-width:width));
        String wideNext=ir.emit(pack.lines,"sext i32 "+inc+" to i64");
        String repeat=ir.emit(pack.lines,test+wideNext+", "+threshold);
        fast.lines.add(iv+" = phi i32 [ "+l.start()+", %"+l.before().name+" ], [ "+inc+", %"+fast.name+" ]");
        Map<String,String> direct=new LinkedHashMap<>();
        direct.put(iv,l.start());
        for (String name:seeds.keySet()) {
            String init=extrema.containsKey(name) || name.equals(prefix)?splat(pack.setup,l.initial().get(name)):"zeroinitializer";
            if (winner!=null && winner.includes(name))
                init=splat(pack.setup,name.equals(winner.value())?l.initial().get(name):winner.startPosition(l,reverse));
            direct.put(seeds.get(name),init);
            if (winner!=null) direct.put(alternate.get(name),init);
            fast.lines.add(seeds.get(name)+" = phi "+V4+" [ "+init+", %"+l.before().name+" ], [ "+sums.get(name)+", %"+fast.name+" ]");
            if (winner!=null) fast.lines.add(alternate.get(name)+" = phi "+V4+" [ "+init+", %"+l.before().name+" ], [ "+odd.get(name)+", %"+fast.name+" ]");
        }
        fast.lines.addAll(pack.lines);
        fast.lines.add("br i1 "+repeat+", label %"+fast.name+", label %"+exit.name);
        Map<String,String> tail=new LinkedHashMap<>();
        tail.put(l.index(),inc);
        if (winner!=null) {
            joinWinners(exit.lines,winner,reverse,sums,odd);
            combineWinner(exit.lines,l,winner,reverse,sums,tail);
        }
        for (String name:seeds.keySet()) {
            if (winner!=null && winner.includes(name)) continue;
            if (name.equals(prefix)) {
                tail.put(name,ir.emit(exit.lines,"extractelement "+V4+" "+sums.get(name)+", i32 "+(reverse?0:3)));
                continue;
            }
            String sum=l.initial().get(name);
            for (int j=0;j<4;j++) {
                String lane=ir.emit(exit.lines,"extractelement "+V4+" "+sums.get(name)+", i32 "+j);
                if (extrema.containsKey(name)) {
                    String take=ir.emit(exit.lines,"icmp "+extrema.get(name)+" i32 "+lane+", "+sum);
                    sum=ir.emit(exit.lines,"select i1 "+take+", i32 "+lane+", i32 "+sum);
                } else sum=ir.emit(exit.lines,"add i32 "+sum+", "+lane);
            }
            tail.put(name,sum);
        }
        if (fixed && pack.guards.isEmpty()) {
            List<String> straight=new ArrayList<>(pack.setup);
            for (String line:pack.lines) straight.add(renameValues(line,direct));
            for (String line:exit.lines) straight.add(renameValues(line,direct));
            for (int k=width;k<count;k++) {
                Map<String,String> names=new LinkedHashMap<>(tail);
                names.put(l.condition(),"true");
                for (String line:l.instructions()) {
                    int at=line.indexOf(" = ");
                    if (at>=0) names.put(line.substring(0,at),ir.fresh());
                    straight.add(renameValues(line,names));
                }
                for (String n:l.initial().keySet()) tail.put(n,renameValues(l.next().get(n),names));
            }
            l.before().lines.addAll(l.before().lines.size()-1,straight);
            String cond=l.condition();
            String endBlock=terminator(l.head()).substring(terminator(l.head()).lastIndexOf('%')+1);
            l.head().lines.clear();
            for (String n:l.initial().keySet()) l.head().lines.add(n+" = add i32 "+tail.get(n)+", 0");
            l.head().lines.add(cond+" = icmp eq i32 0, 1");
            l.head().lines.add("br label %"+endBlock);
            blocks.remove(l.body().name);
            return true;
        }
        exit.lines.add("br label %"+l.head().name);
        l.before().lines.remove(l.before().lines.size()-1);
        l.before().lines.addAll(pack.setup);
        l.before().lines.add("br i1 "+enter+", label %"+fast.name+", label %"+l.head().name);
        for(int i=0;i<l.initial().size();i++) {
            String line=l.head().lines.get(i);
            String name=line.substring(0,line.indexOf(" = "));
            l.head().lines.set(i,line+", [ "+tail.get(name)+", %"+exit.name+" ]");
        }
        blocks.put(fast.name,fast);
        blocks.put(exit.name,exit);

        if (!inclusive && !reverse && !seeds.isEmpty())
            new CycleReduction(ir).run(blocks,l,l.head(),fast);
        return true;
    }

    String horizontal(List<String> code,String op,String value) {
        for (String shuffle:List.of("2, i32 3, i32 0, i32 1","1, i32 0, i32 3, i32 2")) {
            String other=ir.emit(code,"shufflevector "+V4+" "+value+", "+V4+" poison, "+V4+" <i32 "+shuffle+">");
            value=ir.emit(code,op+" "+V4+" "+value+", "+other);
        }
        return ir.emit(code,"extractelement "+V4+" "+value+", i32 0");
    }

    Span loadRange(String v) { return Span.get(ir.privateLoads,v); }

    boolean firstWins(Loop l,Winner winner) {
        Integer seed=constant(l.initial().get(winner.value()));
        Span domain=ir.privateLoads.get(winner.candidate());
        if (seed!=null && domain==null) {
            LoopOptimizer.OffsetLoad adj=ir.loops.adjustedLoad(l,winner);
            if (adj!=null) domain=adj.at(ir.privateLoads.get(adj.load()),
                    constant(adj.offset().equals(l.index())?l.start():adj.offset()));
        }
        if (seed==null || domain==null) return false;
        if (winner.predicate().equals("slt"))
            return winner.last()?domain.hi()<=seed:domain.hi()<seed;
        return winner.last()?domain.lo()>=seed:domain.lo()>seed;
    }

    void forwardWinner(Loop l,Winner winner,BasicBlock exit,boolean firstWins) {
        LoopOptimizer.OffsetLoad adj=ir.loops.adjustedLoad(l,winner);
        if (adj!=null && !firstWins) return;
        if ((adj==null && l.instructions().size()!=6) || exit==null || exit.predecessors.size()!=1
                || !exit.predecessors.contains(l.head())) return;
        String gep=null,ptr=null;
        for (String s:l.instructions()) {
            Matcher ld=READ32.matcher(s);
            if (ld.matches() && ld.group(1).equals(adj==null?winner.candidate():adj.load())) ptr=ld.group(2);
            if (s.contains(" = getelementptr [")) gep=s;
            if (s.startsWith("store ") || s.contains("call ")) return;
        }
        if (ptr==null || gep==null || !gep.startsWith(ptr+" = ")) return;
        Matcher g=ARRAY_GEP.matcher(gep.substring(ptr.length()+3));
        if (!g.matches() || !g.group(3).equals(l.index())) return;
        String root=g.group(2);
        Integer initial=constant(l.initial().get(winner.position()));
        if (!firstWins && (initial==null || initial<0 || initial>=ir.scans.sentinel.capacity(root))) return;
        String prefix="getelementptr "+g.group(1)+", ptr "+root+", i32 0, i32 ";
        String address=null;
        for (int i=0;i<exit.lines.size();i++) {
            String s=exit.lines.get(i);
            if (s.startsWith("store ") || s.contains("call ")) return;
            if (s.endsWith(" = "+prefix+winner.position())) address=s.substring(0,s.indexOf(" = "));
            Matcher ld=READ32.matcher(s);
            if (address==null || !ld.matches() || !ld.group(2).equals(address)) continue;
            List<String> code=new ArrayList<>();
            String v=winner.value();
            if (adj!=null) {
                String d=adj.offset().equals(l.index())?winner.position():adj.offset();
                String undo=adj.op().equals("add")?"sub i32 "+v+", "+d:
                        adj.right()?"sub i32 "+d+", "+v:"add i32 "+v+", "+d;
                v=ir.emit(code,undo);
            }
            if (!firstWins) {
                String slot=ir.emit(code,prefix+initial);
                String x=ir.emit(code,"load i32, ptr "+slot);
                String old=ir.emit(code,"freeze i32 "+x);
                String same=ir.emit(code,"icmp eq i32 "+winner.position()+", "+initial);
                v=ir.emit(code,"select i1 "+same+", i32 "+old+", i32 "+v);
            }
            code.add(ld.group(1)+" = add i32 "+v+", 0");
            exit.lines.remove(i);
            exit.lines.addAll(i,code);
            return;
        }
    }

}
