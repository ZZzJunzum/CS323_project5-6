package impl;

import java.util.*;
import java.util.regex.*;
import static impl.IR.*;

// Preserve signed division toward zero. Use a shorter sequence only within proven bounds.
final class Arithmetic {
    private final Optimizer ir;
    Arithmetic(Optimizer ir) { this.ir = ir; }

    private static final Pattern LOW_MASK=Pattern.compile("and i32 (%\\w+), (\\d+)");

    void composeMaskedValues(Collection<BasicBlock> blocks) {
        record Low(String root,int scale,int bias,int mask,boolean masked,boolean arithmetic) {}
        for (BasicBlock b:blocks) {
            if (b.lines.stream().anyMatch(s->s.contains(" = call "))) continue;
            if (b.lines.stream().filter(s->s.contains(" = and i32 ")).limit(2).count()<2) continue;
            boolean writes=b.lines.stream().anyMatch(s->s.startsWith("store "));
            Set<String> indices=new HashSet<>();
            if (writes) for (String use:b.lines) if (use.contains(" = getelementptr "))
                indices.add(use.substring(use.lastIndexOf(' ')+1));
            Map<String,Low> forms=new LinkedHashMap<>();
            List<String> out=new ArrayList<>();
            for (String line:b.lines) {
                int at=line.indexOf(" = ");
                if (at<0) { out.add(line);continue; }
                String name=line.substring(0,at), rhs=line.substring(at+3);
                Matcher bit=LOW_MASK.matcher(rhs),op=BINARY.matcher(rhs);
                if (bit.matches()) {
                    Integer mask=constant(bit.group(2));
                    if (mask!=null && mask>0 && (mask & (mask+1))==0) {
                        String x=bit.group(1);
                        Low prev=forms.getOrDefault(x,new Low(x,1,0,Integer.MAX_VALUE,false,false));
                        if (prev.masked && prev.arithmetic && mask<=prev.mask && (!writes || indices.contains(name))) {
                            String term=prev.root;
                            int a=prev.scale&mask, d=prev.bias&mask;
                            if (a!=1) term=ir.emit(out,"mul i32 "+term+", "+a);
                            if (d!=0) term=ir.emit(out,"add i32 "+term+", "+d);
                            line=name+" = and i32 "+term+", "+mask;
                        }
                        forms.put(name,new Low(prev.root,prev.scale,prev.bias,Math.min(mask,prev.mask),true,false));
                    }
                } else if (op.matches() && op.group(2).startsWith("%")) {
                    String x=op.group(2);
                    Integer k=constant(op.group(3));
                    if (k!=null) {
                        Low v=forms.getOrDefault(x,new Low(x,1,0,Integer.MAX_VALUE,false,false));
                        int a=v.scale,d=v.bias;
                        switch (op.group(1)) {
                            case "add" -> d+=k;
                            case "sub" -> d-=k;
                            case "mul" -> {a*=k;d*=k;}
                            case "shl" -> {if (k<0 || k>31) {out.add(line);continue;} a<<=k;d<<=k;}
                            default -> {out.add(line);continue;}
                        }
                        forms.put(name,new Low(v.root,a,d,v.mask,v.masked,true));
                    }
                }
                out.add(line);
            }
            b.lines=out;
        }
    }

    void reduceConstantMultiplication(Collection<BasicBlock> blocks) {
        for (BasicBlock block : blocks) {
            if (block.lines.size()>100) continue;
            List<String> result = new ArrayList<>();
            for (String line : block.lines) {
                Matcher multiplication = Pattern.compile("(%[A-Za-z0-9_]+) = mul i32 ([^,]+), (.+)").matcher(line);
                if (!multiplication.matches()) { result.add(line); continue; }
                String x = multiplication.group(2);
                Integer multiplier = constant(multiplication.group(3));
                if (multiplier == null) {
                    multiplier = constant(x);
                    x = multiplication.group(3);
                }
                if (multiplier == null || multiplier < 3) { result.add(line); continue; }
                long power = (long) multiplier - 1;
                boolean subtract = false;
                if ((power & (power - 1)) != 0) { power = (long) multiplier + 1; subtract = true; }
                if ((power & (power - 1)) != 0) { result.add(line); continue; }
                String shifted = ir.emit(result, "shl i32 " + x + ", " + Long.numberOfTrailingZeros(power));
                result.add(multiplication.group(1) + " = " + (subtract ? "sub" : "add") + " i32 " + shifted + ", " + x);
            }
            block.lines = result;
        }
    }

    String adjustedReciprocal(List<String> out,String divisor,boolean small) {
        String d=ir.emit(out,"freeze i32 "+divisor);
        String zero=ir.emit(out,"icmp eq i32 "+d+", 0");
        String safe=ir.emit(out,"select i1 "+zero+", i32 1, i32 "+d);
        String fp=small?"float":"double", word=small?"i32":"i64";
        String value=ir.emit(out,"sitofp i32 "+safe+" to "+fp);
        String inv=ir.emit(out,"fdiv "+fp+" 1.000000e+00, "+value);
        String bits=ir.emit(out,"bitcast "+fp+" "+inv+" to "+word);
        String more=ir.emit(out,"add "+word+" "+bits+", 1");
        return ir.emit(out,"bitcast "+word+" "+more+" to "+fp);
    }

    private record Reciprocal(String multiplier, String magnitude, String adjustment) {}

    private Reciprocal prepareReciprocal(List<String> out, String divisor) {
        String d=ir.emit(out,"freeze i32 "+divisor);
        String sign=ir.emit(out,"ashr i32 "+d+", 31");
        String flipped=ir.emit(out,"xor i32 "+d+", "+sign);
        String absolute=ir.emit(out,"sub i32 "+flipped+", "+sign);
        String zero=ir.emit(out,"icmp eq i32 "+absolute+", 0");
        String safe=ir.emit(out,"select i1 "+zero+", i32 1, i32 "+absolute);
        String adj=ir.emit(out,"sub i32 "+safe+", 1");
        String wide=ir.emit(out,"zext i32 "+safe+" to i64");
        String q=ir.emit(out,"udiv i64 -1, "+wide);
        String m=ir.emit(out,"add i64 "+q+", 2");
        return new Reciprocal(m,wide,adj);
    }

    private void directRemainder(List<String> out, String name, String x, Reciprocal reciprocal) {
        String wide=ir.emit(out,"sext i32 "+x+" to i64");
        String low=ir.emit(out,"mul i64 "+wide+", "+reciprocal.multiplier);
        String fraction=ir.emit(out,"zext i64 "+low+" to i128");
        String d=ir.emit(out,"zext i64 "+reciprocal.magnitude+" to i128");
        String product=ir.emit(out,"mul i128 "+fraction+", "+d);
        String high=ir.emit(out,"lshr i128 "+product+", 64");
        String result=ir.emit(out,"trunc i128 "+high+" to i32");
        String sign=ir.emit(out,"ashr i32 "+x+", 31");
        String adjust=ir.emit(out,"and i32 "+sign+", "+reciprocal.adjustment);
        out.add(name+" = sub i32 "+result+", "+adjust);
    }

    private static final Pattern VARIABLE_REM = Pattern.compile("(%\\w+) = srem i32 ([^,]+), (%\\w+)");

    private static final Pattern VARIABLE_QUOTIENT=Pattern.compile("(%\\w+) = sdiv i32 ([^,]+), (%\\w+)");

    private String highMultiplier(List<String> dst,String d) {
        String frozen=ir.emit(dst,"freeze i32 "+d);
        String zero=ir.emit(dst,"icmp eq i32 "+frozen+", 0");
        String safe=ir.emit(dst,"select i1 "+zero+", i32 1, i32 "+frozen);
        String wide=ir.emit(dst,"sext i32 "+safe+" to i64");
        String sign=ir.emit(dst,"ashr i64 "+wide+", 63");
        String odd=ir.emit(dst,"or i64 "+sign+", 1");
        String reciprocal=ir.emit(dst,"sdiv i64 4611686018427387904, "+wide);
        String next=ir.emit(dst,"add i64 "+reciprocal+", "+odd);
        return next;
    }

    private String scaledQuotient(List<String> out,String x,String inverse) {
        String a=ir.emit(out,"sext i32 "+x+" to i128");
        String scale=ir.emit(out,"sext i64 "+inverse+" to i128");
        String product=ir.emit(out,"mul i128 "+a+", "+scale);
        String high=ir.emit(out,"ashr i128 "+product+", 62");
        String sign=ir.emit(out,"lshr i128 "+product+", 127");
        String q=ir.emit(out,"trunc i128 "+high+" to i32");
        String adjust=ir.emit(out,"trunc i128 "+sign+" to i32");
        return ir.emit(out,"add i32 "+q+", "+adjust);
    }

    private record DivPart(String x,String d,String q,int scale) {}

    private void collectDivisions(List<String> setup,BasicBlock body,Set<String> local) {
        Map<String,DivPart> parts=new LinkedHashMap<>();
        List<String> out=new ArrayList<>();
        for (String line:body.lines) {
            int cut=line.indexOf(" = ");
            if (cut<0) {out.add(line);continue;}
            Matcher m=BINARY.matcher(line.substring(cut+3));
            if (!m.matches()) {out.add(line);continue;}
            String dst=line.substring(0,cut),op=m.group(1),x=m.group(2),y=m.group(3);
            if (op.equals("sdiv") || op.equals("srem")) {
                if (y.startsWith("%") && !local.contains(y))
                    parts.put(dst,new DivPart(x,y,op.equals("sdiv")?dst:null,1));
            } else if (op.equals("mul") || op.equals("shl")) {
                String v=parts.containsKey(x)?x:y;
                DivPart a=parts.get(v);
                if (a!=null) {
                    int k=ir.recurrences.inputScale(m,v);
                    if (k!=0) parts.put(dst,new DivPart(a.x,a.d,a.q,k*a.scale));
                }
            } else if (op.equals("add") || op.equals("sub")) {
                DivPart a=parts.get(x),b=parts.get(y);
                if (a!=null && b!=null && (a.q==null)!=(b.q==null) && a.x.equals(b.x) && a.d.equals(b.d)) {
                    int k=op.equals("sub")?-b.scale:b.scale;
                    int quot=a.q!=null?a.scale:k,rem=a.q!=null?k:a.scale;
                    String q=a.q!=null?a.q:b.q;
                    String product=ir.emit(setup,"mul i32 "+a.d+", "+rem);
                    String coeff=ir.emit(setup,"sub i32 "+quot+", "+product);
                    String scaled=ir.emit(out,"mul i32 "+q+", "+coeff);
                    String value=ir.emit(out,"mul i32 "+a.x+", "+rem);
                    line=dst+" = add i32 "+scaled+", "+value;
                }
            }
            out.add(line);
        }
        body.lines=out;
    }

    void lowerInvariantDivision(BasicBlock before, BasicBlock head, BasicBlock fast) {
        Set<String> local=new HashSet<>();
        for (BasicBlock block:List.of(head,fast)) for (String line:block.lines) {
            int end=line.indexOf(" = ");
            if (end>=0) local.add(line.substring(0,end));
        }
        Map<String,Reciprocal> cache=new LinkedHashMap<>();
        Map<String,String> inverses=new LinkedHashMap<>();
        List<String> setup=new ArrayList<>(), lines=new ArrayList<>();
        collectDivisions(setup,fast,local);
        for (String line:fast.lines) {
            Matcher m=VARIABLE_REM.matcher(line);
            boolean rem=m.matches();
            if (!rem) m=VARIABLE_QUOTIENT.matcher(line);
            if ((!rem && !m.matches()) || local.contains(m.group(3))) {
                lines.add(line);
                continue;
            }
            String dst=m.group(1),x=m.group(2),d=m.group(3);
            if (rem) {
                Reciprocal r=cache.computeIfAbsent(d,k->prepareReciprocal(setup,k));
                directRemainder(lines,dst,x,r);
                continue;
            }
            String inv=inverses.computeIfAbsent(d,k->highMultiplier(setup,k));
            String q=scaledQuotient(lines,x,inv);
            lines.add(dst+" = add i32 "+q+", 0");
        }
        before.lines.addAll(before.lines.size()-1,setup);
        fast.lines=lines;
    }

    private String nonnegativeOnEntry(BasicBlock block) {
        if (block.predecessors.size()!=1) return null;
        BasicBlock pred=block.predecessors.get(0);
        Matcher branch=COND.matcher(terminator(pred));
        if (!branch.matches() || branch.group(2).equals(branch.group(3))) return null;
        boolean yes=branch.group(2).equals(block.name);
        String prefix=branch.group(1)+" = ";
        for (String line:pred.lines) if (line.startsWith(prefix)) {
            Matcher m=COMPARE.matcher(line.substring(prefix.length()));
            if (!m.matches()) return null;
            Integer limit=constant(m.group(3));
            if (limit==null) return null;
            boolean positive=switch(m.group(1)) {
                case "sgt" -> yes && limit>=-1;
                case "sge" -> yes && limit>=0;
                case "sle" -> !yes && limit>=-1;
                case "slt" -> !yes && limit>=0;
                default -> false;
            };
            if (positive) return m.group(2);
        }
        return null;
    }

    void remainderTests(Collection<BasicBlock> blocks) {
        Map<String,Integer> references=new LinkedHashMap<>();
        for (BasicBlock block:blocks) for (String line:block.lines) {
            Matcher token=REGISTER.matcher(line);
            while (token.find()) references.merge(token.group(),1,Integer::sum);
        }
        for (BasicBlock b:blocks) {
            Map<String,String> remainders=new LinkedHashMap<>();
            List<String> out=new ArrayList<>();
            for (String line:b.lines) {
                int eq=line.indexOf(" = ");
                if (eq<0) { out.add(line); continue; }
                String name=line.substring(0,eq), rhs=line.substring(eq+3);
                if (rhs.startsWith("srem i32 ") && references.getOrDefault(name,0)==2)
                    remainders.put(name,rhs);
                Matcher cmp=COMPARE.matcher(rhs);
                if (!cmp.matches() || !(cmp.group(1).equals("eq") || cmp.group(1).equals("ne"))) {
                    out.add(line); continue;
                }
                int side=remainders.containsKey(cmp.group(2))?2:3;
                Matcher rem=BINARY.matcher(remainders.getOrDefault(cmp.group(side),""));
                Integer r=constant(cmp.group(5-side));
                if (!rem.matches() || r==null) { out.add(line); continue; }
                Integer divisor=constant(rem.group(3));
                if (divisor==null || divisor==0) { out.add(line); continue; }
                long d=Math.abs((long)divisor);
                if (d<=1 || Math.abs((long)r)>=d || (r!=0 && (d&(d-1))==0)) {
                    out.add(line); continue;
                }
                int t=Long.numberOfTrailingZeros(d);
                String x=rem.group(2);
                if (r==0 && (d&(d-1))==0) {
                    String low=ir.emit(out,"and i32 "+x+", "+(d-1));
                    out.add(name+" = icmp "+cmp.group(1)+" i32 "+low+", 0");
                    continue;
                }
                int odd=(int)(d>>>t), inv=1;
                for (int j=0;j<5;j++) inv*=2-odd*inv;
                long lo=r>0?0:((long)Integer.MIN_VALUE-r)/d;
                long hi=r<0?0:((long)Integer.MAX_VALUE-r)/d;
                int bias=-r*inv-((int)lo<<t);
                String value=ir.emit(out,"mul i32 "+x+", "+inv);
                value=ir.emit(out,"add i32 "+value+", "+bias);
                if (t>0) {
                    String a=ir.emit(out,"lshr i32 "+value+", "+t);
                    String c=ir.emit(out,"shl i32 "+value+", "+(32-t));
                    value=ir.emit(out,"or i32 "+a+", "+c);
                }
                String sense=cmp.group(1).equals("eq")?"ule":"ugt";
                out.add(name+" = icmp "+sense+" i32 "+value+", "+(hi-lo));
            }
            b.lines=out;
        }
    }

    void oneCorrection(Collection<BasicBlock> blocks,Map<String,Span> known) {
        Map<String,Integer> uses=new LinkedHashMap<>();
        for (BasicBlock b:blocks) for (String line:b.lines) {
            int at=line.indexOf(" = ");
            Matcher m=REGISTER.matcher(at<0?line:line.substring(at+3));
            while (m.find()) uses.merge(m.group(),1,Integer::sum);
        }
        for (BasicBlock b:blocks) {
            if (b.lines.size()<4*2) continue;
            Map<String,String> defs=new LinkedHashMap<>();
            for (String line:b.lines) {
                int at=line.indexOf(" = ");
                if (at>0) defs.put(line.substring(0,at),line.substring(at+3));
            }
            Set<String> taken=new HashSet<>();
            Map<String,List<String>> replacements=new LinkedHashMap<>();
            for (int j=b.lines.size()-1;j>=0;j--) {
                String line=b.lines.get(j);
                int at=line.indexOf(" = srem i32 ");
                if (at<1) continue;
                String out=line.substring(0,at);
                if (taken.contains(out)) continue;
                Matcher rem=BINARY.matcher(line.substring(at+3));
                if (!rem.matches()) continue;
                Integer d=constant(rem.group(3));
                if (d==null || d<3) continue;
                String x=out;
                List<String> terms=new ArrayList<>(),chain=new ArrayList<>();
                long width=0;
                while (terms.size()<16) {
                    Matcher r=BINARY.matcher(defs.getOrDefault(x,""));
                    if (!r.matches() || !r.group(1).equals("srem") || !r.group(3).equals(rem.group(3))
                            || uses.getOrDefault(r.group(2),0)!=1 || !x.equals(out) && uses.getOrDefault(x,0)!=1) break;
                    Matcher a=BINARY.matcher(defs.getOrDefault(r.group(2),""));
                    if (!a.matches() || !a.group(1).equals("add")) break;
                    String u=a.group(2),v=a.group(3);
                    Span left=Span.get(known,u),right=Span.get(known,v);
                    if (left.magnitude()>=d || right.magnitude()>=d) break;
                    if (left.magnitude()<right.magnitude()) { String swap=u;u=v;v=swap; }
                    width+=Math.min(left.magnitude(),right.magnitude());
                    if (width>=d || width+d>Integer.MAX_VALUE) break;
                    terms.add(v);
                    chain.add(x);chain.add(r.group(2));
                    x=u;
                }
                if (terms.size()<4) continue;
                taken.addAll(chain);
                Collections.reverse(terms);
                List<String> code=new ArrayList<>();
                String neg=ir.emit(code,"icmp slt i32 "+x+", 0");
                String shift=ir.emit(code,"select i1 "+neg+", i32 "+(d-1)+", i32 "+(-d));
                String r=ir.emit(code,"add i32 "+x+", "+shift);
                String sign=ir.emit(code,"ashr i32 "+x+", 31");
                List<String> flags=new ArrayList<>();
                for (String t:terms) {
                    r=ir.emit(code,"add i32 "+r+", "+t);
                    flags.add(ir.emit(code,"xor i32 "+sign+", "+r));
                }
                String match=ir.recurrences.reducePairs(code,"and i32",flags);
                String crossed=ir.emit(code,"icmp sge i32 "+match+", 0");
                String offset=ir.emit(code,"select i1 "+crossed+", i32 "+sign+", i32 "+shift);
                code.add(out+" = sub i32 "+r+", "+offset);
                replacements.put(out,code);
            }
            if (taken.isEmpty()) continue;
            List<String> lines=new ArrayList<>();
            for (String line:b.lines) {
                int at=line.indexOf(" = ");
                String name=at<0?"":line.substring(0,at);
                if (replacements.containsKey(name)) lines.addAll(replacements.get(name));
                else if (!taken.contains(name)) lines.add(line);
            }
            b.lines=lines;
        }
    }

    void combineRemainders(Collection<BasicBlock> blocks,Map<String,Span> known) {
        Map<String,Integer> uses=new LinkedHashMap<>();
        for (BasicBlock block:blocks) for (String line:block.lines) {
            int eq=line.indexOf(" = ");
            Matcher m=REGISTER.matcher(eq<0?line:line.substring(eq+3));
            while (m.find()) uses.merge(m.group(),1,Integer::sum);
        }
        for (BasicBlock block:blocks) {
            Map<String,Integer> consumer=new LinkedHashMap<>();
            for (int i=0;i<block.lines.size();i++) {
                String line=block.lines.get(i);
                int eq=line.indexOf(" = ");
                if (eq<0) continue;
                Matcher m=REGISTER.matcher(line.substring(eq+3));
                while (m.find()) if (uses.getOrDefault(m.group(),0)==1) consumer.put(m.group(),i);
            }
            for (int i=0;i<block.lines.size();i++) {
                String line=block.lines.get(i);
                int at=line.indexOf(" = srem i32 ");
                if (at<0) continue;
                Matcher rem=BINARY.matcher(line.substring(at+3));
                if (!rem.matches() || constant(rem.group(3))==null) continue;
                String src=rem.group(2), dst=line.substring(0,at), value=dst;
                Span range=Span.get(known,src);
                boolean positive=range.lo()>=0;
                if (!positive && range.hi()>0) continue;
                Map<String,Span> enlarged=new LinkedHashMap<>();
                enlarged.put(dst,range);
                int pos=i;
                while (consumer.getOrDefault(value,-1)>pos) {
                    pos=consumer.get(value);
                    String next=block.lines.get(pos);
                    int eq=next.indexOf(" = ");
                    Matcher op=BINARY.matcher(next.substring(eq+3));
                    if (!op.matches()) break;
                    String kind=op.group(1), a=op.group(2), b=op.group(3);
                    if (kind.equals("srem") && a.equals(value) && b.equals(rem.group(3))) {
                        block.lines.set(i,dst+" = add i32 "+src+", 0");
                        known.putAll(enlarged);
                        break;
                    }
                    Span other=Span.get(known,value.equals(a)?b:a);
                    if (kind.equals("add") && (positive?other.lo()>=0:other.hi()<=0))
                        range=Span.of(range.lo()+other.lo(),range.hi()+other.hi());
                    else if (kind.equals("mul") && other.lo()>=0) range=range.product(other);
                    else if (kind.equals("shl") && value.equals(a) && other.lo()==other.hi() && other.lo()>=0 && other.lo()<32)
                        range=Span.of(range.lo()<<other.lo(),range.hi()<<other.lo());
                    else break;
                    if (range.equals(Span.FULL)) break;
                    value=next.substring(0,eq);
                    enlarged.put(value,range);
                }
            }
        }
    }

    private static final class WeightedSum {
        final Map<String,Long> factors=new LinkedHashMap<>();
        long bias;
        int multiplications;
        boolean collect(String value,long factor,Map<String,String> expressions,Map<String,Span> known,int depth) {
            Integer literal=constant(value);
            if (literal!=null) {bias+=factor*literal;return literal>=0;}
            if (!value.startsWith("%") || depth>5 || factors.size()>3) return false;
            Matcher op=BINARY.matcher(expressions.getOrDefault(value,""));
            if (op.matches()) {
                String x=op.group(2), y=op.group(3);
                Span a=Span.get(known,x), b=Span.get(known,y);
                if (a.lo()>=0 && b.lo()>=0) {
                    if (op.group(1).equals("add") && a.hi()+b.hi()<=Integer.MAX_VALUE)
                        return collect(x,factor,expressions,known,depth+1)
                                && collect(y,factor,expressions,known,depth+1);
                    if (op.group(1).equals("mul") && a.hi()*b.hi()<=Integer.MAX_VALUE) {
                        Integer u=constant(x), v=constant(y);
                        if (u!=null || v!=null) {
                            multiplications++;
                            return collect(u==null?x:y,factor*(u==null?v:u),expressions,known,depth+1);
                        }
                    }
                }
            }
            factors.merge(value,factor,Long::sum);
            return true;
        }
    }

    private String fractionalProduct(List<String> result,String x,long reciprocal,
                                     Map<String,String> expressions,Map<String,Span> known) {
        WeightedSum sum=new WeightedSum();
        if (sum.collect(x,reciprocal,expressions,known,0) && sum.multiplications>0
                && !sum.factors.isEmpty() && sum.factors.size()<=3) {
            String total=null;
            for (var entry:sum.factors.entrySet()) {
                String wide=ir.emit(result,"zext i32 "+entry.getKey()+" to i64");
                String product=ir.emit(result,"mul i64 "+wide+", "+entry.getValue());
                total=total==null?product:ir.emit(result,"add i64 "+total+", "+product);
            }
            if (sum.bias!=0) total=ir.emit(result,"add i64 "+total+", "+sum.bias);
            return total;
        }
        String wide=ir.emit(result,"zext i32 "+x+" to i64");
        return ir.emit(result,"mul i64 "+wide+", "+reciprocal);
    }

    private record LinearInput(String source,long scale,long bias) {}
    private LinearInput linearInput(String x,Map<String,String> expr,Map<String,Span> known) {
        String v=x;
        long scale=1,bias=0;
        for (int i=0;i<5;i++) {
            Matcher op=BINARY.matcher(expr.getOrDefault(v,""));
            if (!op.matches()) break;
            Integer k=constant(op.group(3));
            if (k==null) break;
            long a=scale,b=bias;
            if (op.group(1).equals("add")) b+=scale*k;
            else if (op.group(1).equals("sub")) b-=scale*k;
            else if (op.group(1).equals("mul") && k>0) a*=k;
            else if (op.group(1).equals("shl") && k>=0 && k<=30) a<<=k;
            else break;
            if (a>Integer.MAX_VALUE || Math.abs(b)>Integer.MAX_VALUE) break;
            Span input=Span.get(known,op.group(2));
            if (a*input.lo()+b<Integer.MIN_VALUE || a*input.hi()+b>Integer.MAX_VALUE) break;
            scale=a;
            bias=b;
            v=op.group(2);
        }
        return new LinearInput(v,scale,bias);
    }

    private record Fraction(int slope,int intercept) {}

    private Fraction affineFraction(LinearInput f,Span domain,long d) {
        if (f.scale<=1) return null;
        final long unit=1L<<32;
        long j=-Math.floorDiv(f.bias,f.scale),x0=j*f.scale+f.bias;
        long m=(unit*f.scale+d-1)/d,z=(unit*x0+d-1)/d;
        long e=m*d-unit*f.scale,h=z*d-unit*x0;
        if (e<=h) { m++; e+=d; }
        if (domain.hi()-j>(unit-1-h)/e || j-domain.lo()>(unit-1+h)/e) return null;
        return new Fraction((int)m,(int)z-(int)m*(int)j);
    }

    private boolean narrowRemainder(List<String> out,String name,String x,long d,Span range,
                                    Map<String,String> expr,Map<String,Span> known) {
        long unit=1L<<32, magic=(unit-1)/d+1, error=magic*d-unit;
        if (error==0) return false;
        Matcher prior=BINARY.matcher(expr.getOrDefault(x,""));
        if (prior.matches()) {
            if (prior.group(1).equals("sdiv")) return false;
            if (prior.group(1).equals("srem")) {
                Integer divisor=constant(prior.group(3));
                Span input=Span.get(known,prior.group(2));
                if (divisor!=null && input.lo()>=0 && input.hi()<2L*Math.abs((long)divisor)) return false;
            }
        }
        LinearInput form=linearInput(x,expr,known);
        boolean need=range.magnitude()*error>=unit;
        Fraction direct=need?affineFraction(form,Span.get(known,form.source),d):null;
        int slope,intercept;
        if (direct!=null) {
            slope=direct.slope;
            intercept=direct.intercept;
        } else {
            if (need) return false;
            if (form.scale<=1 || !sharedFactor(expr,known,x,form,d)) form=new LinearInput(x,1,0);
            slope=(int)(magic*form.scale);
            intercept=(int)(magic*form.bias);
        }
        String low=ir.emit(out,"mul i32 "+form.source+", "+slope);
        if (intercept!=0) low=ir.emit(out,"add i32 "+low+", "+intercept);
        String fraction=ir.emit(out,"zext i32 "+low+" to i64");
        String scaled=ir.emit(out,"mul i64 "+fraction+", "+d);
        String high=ir.emit(out,"lshr i64 "+scaled+", 32");
        if (range.lo()>=0) out.add(name+" = trunc i64 "+high+" to i32");
        else {
            String rem=ir.emit(out,"trunc i64 "+high+" to i32");
            String bias;
            if (form.bias==0 || direct!=null && form.bias>0 && form.bias<form.scale) {
                String sign=ir.emit(out,"ashr i32 "+form.source+", 31");
                bias=ir.emit(out,"and i32 "+sign+", "+(1-d));
            } else {
                String sign=ir.emit(out,"icmp slt i32 "+form.source+", "+(-Math.floorDiv(form.bias,form.scale)));
                bias=ir.emit(out,"select i1 "+sign+", i32 "+(1-d)+", i32 0");
            }
            out.add(name+" = add i32 "+rem+", "+bias);
        }
        return true;
    }

    private boolean sharedFactor(Map<String,String> expr,Map<String,Span> known,String x,LinearInput form,long d) {
        if (expr.size()>320) return false;
        for (String rhs:expr.values()) {
            if (!rhs.startsWith("srem i32 ")) continue;
            Matcher other=BINARY.matcher(rhs);
            if (!other.matches() || x.equals(other.group(2))) continue;
            Integer divisor=constant(other.group(3));
            if (divisor==null || Math.abs(divisor.longValue())!=d) continue;
            LinearInput input=linearInput(other.group(2),expr,known);
            if (form.scale==input.scale && form.source.equals(input.source)) return true;
        }
        return false;
    }

    private String halfOf(List<String> code,String x,int add,Map<String,String> defs) {
        Matcher first=BINARY.matcher(defs.getOrDefault(x,""));
        if (add!=0 && first.matches() && first.group(1).equals("add")) {
            String v=ir.emit(code,"add i32 "+first.group(2)+", "+add);
            x=ir.emit(code,"add i32 "+v+", "+first.group(3));
        } else if (add!=0) x=ir.emit(code,"add i32 "+x+", "+add);
        String sign=ir.emit(code,"lshr i32 "+x+", 31");
        String adjusted=ir.emit(code,"add i32 "+x+", "+sign);
        return ir.emit(code,"ashr i32 "+adjusted+", 1");
    }

    private boolean selectHalf(List<String> code,String dest,String x,Map<String,String> defs) {
        int offset=0;
        Matcher add=BINARY.matcher(defs.getOrDefault(x,""));
        if (add.matches() && add.group(1).equals("add") && constant(add.group(3))!=null) {
            x=add.group(2);
            offset=constant(add.group(3));
        }
        Matcher pick=CHOICE.matcher(defs.getOrDefault(x,""));
        if (!pick.matches()) return false;
        String yes=halfOf(code,pick.group(2),offset,defs);
        String no=halfOf(code,pick.group(3),offset,defs);
        code.add(dest+" = select i1 "+pick.group(1)+", i32 "+yes+", i32 "+no);
        return true;
    }

    private Span underOrder(Map<String,String> expressions,String amount,Matcher cmp,boolean take,
                            String state,Map<String,Span> known) {
        Matcher sum=BINARY.matcher(expressions.getOrDefault(amount,""));
        if (!sum.matches()) return null;
        long bias=0;
        Integer k=constant(sum.group(3));
        if (k!=null) {
            if (sum.group(1).equals("add")) bias=k;
            else if (sum.group(1).equals("sub")) bias=-(long)k;
            else return null;
            sum=BINARY.matcher(expressions.getOrDefault(sum.group(2),""));
            if (!sum.matches()) return null;
        }
        boolean firstSmall=cmp.group(1).startsWith("sl")==take;
        String low=cmp.group(firstSmall?2:3),high=cmp.group(firstSmall?3:2);
        boolean direct=low.equals(sum.group(2)) && high.equals(sum.group(3));
        if (!direct && !(high.equals(sum.group(2)) && low.equals(sum.group(3)))) return null;
        int gap=cmp.group(1).endsWith("t")==take?1:0;
        Span a=Span.get(known,low), b=Span.get(known,high);
        long smallest=low.equals(state)?Math.max(0,a.lo()):a.lo();
        long greatest=b.hi();
        long minHigh=Math.max(smallest+gap,high.equals(state)?Math.max(0,b.lo()):b.lo());
        long maxLow=Math.min(greatest-gap,a.hi());
        if (smallest>maxLow || minHigh>greatest) return null;
        long lo,hi;
        if (sum.group(1).equals("add")) {
            lo=smallest+minHigh;
            hi=greatest+maxLow;
        } else if (sum.group(1).equals("sub")) {
            long minDifference=Math.max(gap,minHigh-maxLow);
            if (direct) { lo=smallest-greatest; hi=-minDifference; }
            else { lo=minDifference; hi=greatest-smallest; }
        } else return null;
        return lo+bias<0 || hi+bias>Integer.MAX_VALUE?null:new Span(lo+bias,hi+bias);
    }

    private Map<String,Span> conditionalDividends(Collection<BasicBlock> blocks,Map<String,Span> known) {
        Map<String,Span> answers=new LinkedHashMap<>();
        Map<String,Integer> uses=new LinkedHashMap<>();
        for (BasicBlock block:blocks) for (String line:block.lines) {
            int at=line.indexOf(" = ");
            Matcher use=REGISTER.matcher(at<0?line:line.substring(at+3));
            while (use.find()) uses.merge(use.group(),1,Integer::sum);
        }
        for (BasicBlock body:blocks) {
            if (body.predecessors.size()!=1 || body.lines.size()>500) continue;
            BasicBlock head=body.predecessors.get(0);
            if (head==body || head.predecessors.size()!=2 || !head.predecessors.contains(body)
                    || !terminator(body).equals("br label %"+head.name)) continue;
            BasicBlock before=head.predecessors.get(head.predecessors.get(0)==body?1:0);
            if (before==head) continue;
            Map<String,String> defs=new LinkedHashMap<>();
            for (String line:body.lines) {
                int at=line.indexOf(" = ");
                if (at>0) defs.put(line.substring(0,at),line.substring(at+3));
            }
            for (String phi:head.lines) {
                int at=phi.indexOf(" = phi i32 ");
                if (at<0) break;
                String seed=edgeValue(phi,before.name),last=edgeValue(phi,body.name);
                if (seed==null || Span.get(known,seed).lo()<0 || !defs.getOrDefault(last,"").startsWith("select i1 ")) continue;
                String state=phi.substring(0,at);
                Map<String,Span> assumed=new LinkedHashMap<>();
                steps: for (var line:defs.entrySet()) {
                    Matcher pick=CHOICE.matcher(line.getValue());
                    if (!pick.matches()) continue;
                    Matcher cmp=COMPARE.matcher(defs.getOrDefault(pick.group(1),""));
                    if (!cmp.matches() || !cmp.group(1).startsWith("s")
                            || !state.equals(cmp.group(2)) && !state.equals(cmp.group(3))) continue;
                    Map<String,Span> local=new LinkedHashMap<>();
                    for (int arm=2;arm<=3;arm++) {
                        String value=pick.group(arm);
                        Matcher rem=BINARY.matcher(defs.getOrDefault(value,""));
                        if (!rem.matches() || !rem.group(1).equals("srem") || constant(rem.group(3))==null
                                || constant(rem.group(3))<=1) continue steps;
                        Span range=underOrder(defs,rem.group(2),cmp,arm==2,state,known);
                        if (range==null) continue steps;
                        if (uses.getOrDefault(value,0)==1) local.put(value,range);
                    }
                    assumed.putAll(local);
                    state=line.getKey();
                        if (state.equals(last)) {
                        answers.putAll(assumed);
                                break;
                    }
                }
            }
        }
        return answers;
    }

    void lowerConstantDivision(Collection<BasicBlock> blocks, Map<String,Span> known) {
        Map<String,Span> singleUse=conditionalDividends(blocks,known);
        for (BasicBlock block : blocks) {
            String nonnegative=nonnegativeOnEntry(block);
            Map<String,String> expressions=new LinkedHashMap<>();
            for (String line:block.lines) {
                int eq=line.indexOf(" = ");
                if (eq>=0) expressions.put(line.substring(0,eq),line.substring(eq+3));
            }
            boolean mixed=block.lines.stream().anyMatch(s->s.contains(" = load i32,")
                    || s.contains(" = call ") || s.startsWith("ret i32 "))
                    || block.lines.stream().filter(s->s.contains(" = srem i32 "))
                    .map(s->s.substring(s.lastIndexOf(", ")+2)).distinct().limit(2).count()==2;
            List<String> result = new ArrayList<>();
            for (String line : block.lines) {
                Matcher division = Pattern.compile("(%[A-Za-z0-9_]+) = (sdiv|srem) i32 ([^,]+), (-?[0-9]+)").matcher(line);
                if (!division.matches()) { result.add(line); continue; }
                Integer divisor = constant(division.group(4));
                if (divisor == null || divisor == 0) { result.add(line); continue; }
                String x = division.group(3);
                long magnitude = Math.abs((long) divisor);
                Span range=singleUse.getOrDefault(division.group(1),Span.get(known,x));
                if (x.equals(nonnegative) && range.hi()>=0) range=new Span(Math.max(0,range.lo()),range.hi());
                boolean remainder=division.group(2).equals("srem");
                if (range.magnitude()<magnitude) {
                    result.add(division.group(1)+" = add i32 "+(remainder?x:"0")+", 0");
                    continue;
                }
                if (range.lo()<0 && magnitude>1 && magnitude<=Integer.MAX_VALUE
                        && range.magnitude()<2*magnitude && remainder) {
                    String value=x;
                    if (range.lo()<=-magnitude) {
                        String small=ir.emit(result,"icmp sle i32 "+x+", "+(-magnitude));
                        String plus=ir.emit(result,"add i32 "+x+", "+magnitude);
                        value=ir.emit(result,"select i1 "+small+", i32 "+plus+", i32 "+x);
                    }
                    if (range.hi()>=magnitude) {
                        String large=ir.emit(result,"icmp sge i32 "+x+", "+magnitude);
                        String minus=ir.emit(result,"sub i32 "+x+", "+magnitude);
                        value=ir.emit(result,"select i1 "+large+", i32 "+minus+", i32 "+value);
                    }
                    result.add(division.group(1)+" = add i32 "+value+", 0");
                    continue;
                }

                if (range.lo()>=0 && (magnitude & (magnitude-1))==0 && remainder) {
                    result.add(division.group(1)+" = and i32 "+x+", "+(magnitude-1));
                    continue;
                }
                if (range.lo()>=0 && remainder) {
                    String value=x;
                    boolean mersenne=(magnitude & (magnitude+1))==0 && range.hi()<=magnitude*magnitude;
                    if (range.hi()>=2*magnitude && mersenne) {
                        String low=ir.emit(result,"and i32 "+x+", "+magnitude);
                        String high=ir.emit(result,"lshr i32 "+x+", "+Long.numberOfTrailingZeros(magnitude+1));
                        value=ir.emit(result,"add i32 "+low+", "+high);
                    }
                    if (range.hi()<2*magnitude || mersenne) {
                        String large=ir.emit(result,"icmp uge i32 "+value+", "+magnitude);
                        String reduced=ir.emit(result,"sub i32 "+value+", "+magnitude);
                        result.add(division.group(1)+" = select i1 "+large+", i32 "+reduced+", i32 "+value);
                        continue;
                    }
                    String occurrence=" = sdiv i32 "+x+", "+division.group(4);
                    if (block.lines.stream().noneMatch(s->s.endsWith(occurrence))) {
                        if (narrowRemainder(result,division.group(1),x,magnitude,range,expressions,known)) continue;
                        long reciprocal=Long.divideUnsigned(-1L,magnitude)+1;
                        String low=fractionalProduct(result,x,reciprocal,expressions,known);
                        String fraction=ir.emit(result,"zext i64 "+low+" to i128");
                        String prod=ir.emit(result,"mul i128 "+fraction+", "+magnitude);
                        String high=ir.emit(result,"lshr i128 "+prod+", 64");
                        result.add(division.group(1)+" = trunc i128 "+high+" to i32");
                        continue;
                    }
                }
                if (mixed && remainder && (magnitude & (magnitude-1))!=0 && range.lo()<0
                        && block.lines.stream().noneMatch(s->s.endsWith(" = sdiv i32 "+x+", "+division.group(4)))) {
                    if (narrowRemainder(result,division.group(1),x,magnitude,range,expressions,known)) continue;
                    long reciprocal=Long.divideUnsigned(-1L,magnitude)+1;
                    LinearInput f=linearInput(x,expressions,known);
                    if (f.scale<=1 || f.bias<0 || f.bias>=f.scale) f=new LinearInput(x,1,0);
                    String wide=ir.emit(result,"sext i32 "+f.source+" to i64");
                    String low=ir.emit(result,"mul i64 "+wide+", "+(reciprocal*f.scale));
                    if (f.bias!=0) low=ir.emit(result,"add i64 "+low+", "+(reciprocal*f.bias));
                    String fraction=ir.emit(result,"zext i64 "+low+" to i128");
                    String prod=ir.emit(result,"mul i128 "+fraction+", "+magnitude);
                    String high=ir.emit(result,"lshr i128 "+prod+", 64");
                    String rem=ir.emit(result,"trunc i128 "+high+" to i32");
                    String sign=ir.emit(result,"ashr i32 "+f.source+", 31");
                    String bias=ir.emit(result,"and i32 "+sign+", "+(1-magnitude));
                    result.add(division.group(1)+" = add i32 "+rem+", "+bias);
                    continue;
                }
                if (range.lo()<0 && magnitude>1 && (magnitude & (magnitude-1))==0 && remainder) {
                    String negative=ir.emit(result,"icmp slt i32 "+x+", 0");
                    String inverse=ir.emit(result,"sub i32 0, "+x);
                    String positive=ir.emit(result,"and i32 "+x+", "+(magnitude-1));
                    String masked=ir.emit(result,"and i32 "+inverse+", "+(magnitude-1));
                    String minus=ir.emit(result,"sub i32 0, "+masked);
                    result.add(division.group(1)+" = select i1 "+negative+", i32 "+minus+", i32 "+positive);
                    continue;
                }
                if (divisor==2 && !remainder && range.lo()<0 &&
                        selectHalf(result,division.group(1),x,expressions)) continue;
                String quotient;
                if (magnitude == 1) quotient = x;
                else if (range.lo()>=0 && (magnitude & (magnitude-1))==0)
                    quotient=ir.emit(result,"lshr i32 "+x+", "+Long.numberOfTrailingZeros(magnitude));
                else if ((magnitude & (magnitude - 1)) == 0) {
                    int shift = Long.numberOfTrailingZeros(magnitude);
                    String sign = shift==1 ? null : ir.emit(result, "ashr i32 " + x + ", 31");
                    String bias = shift==1 ? ir.emit(result, "lshr i32 "+x+", 31")
                            : ir.emit(result, "and i32 " + sign + ", " + (magnitude - 1));
                    String adjusted = ir.emit(result, "add i32 " + x + ", " + bias);
                    quotient = ir.emit(result, "ashr i32 " + adjusted + ", " + shift);
                } else {
                    int shift = 63-Long.numberOfLeadingZeros(magnitude);
                    long scale=1L<<shift, multiplier=(scale+magnitude-1)/magnitude;
                    while (range.magnitude()*(multiplier*magnitude-scale)>=scale) {
                        shift++;
                        scale<<=1;
                        multiplier=(scale+magnitude-1)/magnitude;
                    }
                    String wide = ir.emit(result, (range.lo()>=0?"zext":"sext")+" i32 " + x + " to i64");
                    String product = ir.emit(result, "mul i64 " + wide + ", " + multiplier);
                    String shifted = ir.emit(result, "ashr i64 " + product + ", " + shift);
                    String narrow = ir.emit(result, "trunc i64 " + shifted + " to i32");
                    if (range.lo()>=0) quotient=narrow;
                    else {
                        String sign = ir.emit(result, "lshr i32 " + x + ", 31");
                        quotient = ir.emit(result, "add i32 " + narrow + ", " + sign);
                    }
                }
                if (divisor < 0) quotient = ir.emit(result, "sub i32 0, " + quotient);
                if (division.group(2).equals("sdiv")) result.add(division.group(1) + " = add i32 " + quotient + ", 0");
                else {
                    String product = ir.emit(result, "mul i32 " + quotient + ", " + divisor);
                    result.add(division.group(1) + " = sub i32 " + x + ", " + product);
                }
            }
            block.lines = result;
        }
    }

}

final class QuotientRuns {
    private final Optimizer ir;
    QuotientRuns(Optimizer ir) { this.ir=ir; }

    void run(Map<String,BasicBlock> blocks,BasicBlock head) {
        if (head.predecessors.size()!=2 || head.lines.size()!=4) return;
        Matcher branch=COND.matcher(terminator(head));
        if (!branch.matches() || !head.lines.get(2).startsWith(branch.group(1)+" = ")) return;
        Matcher test=COMPARE.matcher(head.lines.get(2).split(" = ",2)[1]);
        if (!test.matches() || !Set.of("ne","sgt","slt").contains(test.group(1)) || !test.group(3).equals("0")) return;
        String x=test.group(2);
        BasicBlock body=blocks.get(branch.group(2));
        if (body==head || body.predecessors.size()!=1 || !head.predecessors.contains(body)
                || !terminator(body).equals("br label %"+head.name)
                || body.lines.size()<3 || body.lines.size()>4 || branch.group(2).equals(branch.group(3))) return;
        Map<String,String> next=new LinkedHashMap<>(), ops=new HashMap<>();
        for (int i=0;i<2;i++) {
            String phi=head.lines.get(i);
            if (!phi.contains(" = phi i32 ")) return;
            next.put(phi.split(" = ")[0],edgeValue(phi,body.name));
        }
        if (!next.containsKey(x) || next.containsValue(null)) return;
        String sum=next.keySet().stream().filter(s->!s.equals(x)).findFirst().orElseThrow();
        for (String line:body.lines.subList(0,body.lines.size()-1)) {
            String[] parts=line.split(" = ",2);
            if (parts.length!=2 || !BINARY.matcher(parts[1]).matches()) return;
            ops.put(parts[0],parts[1]);
        }
        Matcher div=BINARY.matcher(ops.getOrDefault(next.get(x),""));
        Matcher add=BINARY.matcher(ops.getOrDefault(next.get(sum),""));
        if (!div.matches() || !div.group(1).equals("sdiv") || !div.group(2).equals(x)
                || !add.matches() || !Set.of("add","sub").contains(add.group(1))) return;
        Integer d=constant(div.group(3));
        if (d==null || d<=1 || d>46340) return;
        boolean left=add.group(2).equals(sum);
        if (!left && (!add.group(1).equals("add") || !add.group(3).equals(sum))) return;
        String term=add.group(left?3:2);
        boolean residue=ops.getOrDefault(term,"").equals("srem i32 "+x+", "+d);
        if (!residue && !term.equals(x) && !term.equals(next.get(x))) return;
        if (ops.size()!=(residue?3:2)) return;

        int power=d, width=1;
        while (width<6 && power<=Integer.MAX_VALUE/d) {power*=d;width++;}
        List<String> code=new ArrayList<>();
        List<String> partial=new ArrayList<>();
        for (int j=1,m=d;j<width;j++,m*=d)
            partial.add(ir.emit(code,"sdiv i32 "+x+", "+m));
        String end=next.get(x);
        code.add(end+" = sdiv i32 "+x+", "+power);
        while (partial.size()>1) {
            List<String> merged=new ArrayList<>();
            for (int j=0;j<partial.size();j+=2) {
                String v=partial.get(j);
                if (j+1<partial.size()) v=ir.emit(code,"add i32 "+v+", "+partial.get(j+1));
                merged.add(v);
            }
            partial=merged;
        }
        String middle=partial.get(0), delta;
        if (residue) {
            String a=ir.emit(code,"mul i32 "+middle+", "+(d-1));
            String b=ir.emit(code,"mul i32 "+end+", "+d);
            String t=ir.emit(code,"sub i32 "+x+", "+a);
            delta=ir.emit(code,"sub i32 "+t+", "+b);
        } else delta=ir.emit(code,"add i32 "+middle+", "+term);
        code.add(next.get(sum)+" = "+add.group(1)+" i32 "+sum+", "+delta);
        code.add(terminator(body));
        body.lines=code;
    }
}
