package impl;

import java.util.*;
import java.util.regex.*;
import static impl.IR.*;

// Simplify storage, expand powers and substitute eligible calls before the final function pass.
final class CallOptimizer {
    private final Optimizer ir;
    CallOptimizer(Optimizer ir) { this.ir = ir; }

    private static final Pattern GLOBAL_INT = Pattern.compile("(?:.* = load i32|store i32 [^,]+), ptr (@global\\.[A-Za-z0-9_]+)");
    private static final Pattern POWER = Pattern.compile("(%\\w+) = call i32 @__spl_pow\\(i32 ([^,]+), i32 ([^,)]+)\\)");
    private static final Pattern FIXED_FIELD = Pattern.compile("(%v\\d+) = getelementptr .+, ptr (%v\\d+), i32 0, i32 (\\d+)");
    private static final Pattern AGGREGATE = Pattern.compile("(%v\\d+) = alloca (?:\\[.+\\]|%struct\\.\\w+)");

    List<String> splitRecordArrays(List<String> body) {
        record Stream(String shape,Map<String,String> fields) {}
        record Item(String base,String index) {}
        Map<String,Stream> streams=new LinkedHashMap<>();
        for (String line:body) {
            Matcher alloc=RECORD_ARRAY.matcher(line);
            if (!alloc.matches()) continue;
            Type record=ir.structs.get(alloc.group(3));
            if (record==null || record.fields().size()>32 || record.fields().stream().anyMatch(f->f.type()!=INT)) continue;
            streams.put(alloc.group(1),new Stream("["+alloc.group(2)+" x i32]",new LinkedHashMap<>()));
        }
        if (streams.isEmpty()) return body;
        Map<String,Item> items=new LinkedHashMap<>();
        Map<String,String> baseOfField=new LinkedHashMap<>(), ordinal=new LinkedHashMap<>();
        Map<String,Set<String>> reads=new LinkedHashMap<>();
        for (String line:body) {
            if (line.endsWith(":")) reads.clear();
            Matcher item=RECORD_ITEM.matcher(line), field=RECORD_FIELD.matcher(line);
            if (item.matches() && streams.containsKey(item.group(2))) {
                items.put(item.group(1),new Item(item.group(2),item.group(3)));
            } else if (field.matches() && items.containsKey(field.group(2))) {
                String base=items.get(field.group(2)).base();
                Stream s=streams.get(base);
                baseOfField.put(field.group(1),base);
                ordinal.put(field.group(1),field.group(3));
                if (s!=null) s.fields().computeIfAbsent(field.group(3),k->ir.temporary());
            } else {
                Matcher read=LOAD.matcher(line);
                if (read.matches() && baseOfField.containsKey(read.group(2))) {
                    String base=baseOfField.get(read.group(2));
                    Set<String> used=reads.computeIfAbsent(base,k->new HashSet<>());
                    used.add(ordinal.get(read.group(2)));
                    if (used.size()>3) streams.remove(base);
                }
                int eq=line.indexOf(" = ");
                Matcher operands=REGISTER.matcher(eq<0?line:line.substring(eq+3));
                while (operands.find()) {
                    String use=operands.group();
                    streams.remove(use);
                    Item escaped=items.get(use);
                    if (escaped!=null) streams.remove(escaped.base());
                }
            }
        }
        if (streams.isEmpty()) return body;
        List<String> result=new ArrayList<>();
        for (String line:body) {
            Matcher alloc=RECORD_ARRAY.matcher(line), item=RECORD_ITEM.matcher(line), field=RECORD_FIELD.matcher(line);
            if (alloc.matches() && streams.containsKey(alloc.group(1))) {
                Stream s=streams.get(alloc.group(1));
                for (String pointer:s.fields().values()) result.add(pointer+" = alloca "+s.shape());
                continue;
            }
            if (item.matches() && streams.containsKey(item.group(2))) continue;
            if (field.matches() && items.containsKey(field.group(2))) {
                Item it=items.get(field.group(2));
                Stream s=streams.get(it.base());
                if (s!=null) line=field.group(1)+" = getelementptr "+s.shape()+", ptr "+s.fields().get(field.group(3))
                        +", i32 0, i32 "+it.index();
            }
            result.add(line);
        }
        return result;
    }

    List<String> splitAggregates(List<String> body) {
        Map<String,Map<String,String>> slots=new LinkedHashMap<>();
        Map<String,String> parent=new LinkedHashMap<>(), substitute=new LinkedHashMap<>();
        for (String line:body) {
            Matcher alloca=AGGREGATE.matcher(line);
            if (alloca.matches()) slots.put(alloca.group(1),new LinkedHashMap<>());
        }
        if (slots.isEmpty()) return body;
        for (String line:body) {
            Matcher gep=FIXED_FIELD.matcher(line);
            if (gep.matches() && slots.containsKey(gep.group(2))) {
                String base=gep.group(2), field=gep.group(1);
                if (slots.get(base).size()>=64) { slots.remove(base); continue; }
                parent.put(field,base);
                substitute.put(field,slots.get(base).computeIfAbsent(gep.group(3),k->ir.temporary()));
                continue;
            }
            int pos=line.indexOf(" = ");
            Matcher use=REGISTER.matcher(pos<0 ? line : line.substring(pos+3));
            while (use.find()) {
                String value=use.group();
                slots.remove(value);
                if (!parent.containsKey(value)) continue;
                if (!LOAD.matcher(line).matches() && !STORE.matcher(line).matches()) slots.remove(parent.get(value));
            }
        }
        if (slots.isEmpty()) return body;
        List<String> result=new ArrayList<>();
        for (String line:body) {
            Matcher alloc=AGGREGATE.matcher(line), gep=FIXED_FIELD.matcher(line);
            if (alloc.matches() && slots.containsKey(alloc.group(1))) {
                for (String slot:slots.get(alloc.group(1)).values()) result.add(slot+" = alloca i32");
            } else if (!gep.matches() || !slots.containsKey(gep.group(2))) {
                int at=line.lastIndexOf(", ptr ");
                if (at>=0) {
                    String ptr=line.substring(at+6);
                    if (slots.containsKey(parent.get(ptr))) line=line.substring(0,at+6)+substitute.get(ptr);
                }
                result.add(line);
            }
        }
        return result;
    }

    List<String> loopifyTailCalls(String header, List<String> body) {
        Matcher signature=Pattern.compile("define i32 @(\\w+)\\(((?:i32|ptr) %arg\\d+(?:, (?:i32|ptr) %arg\\d+)*)\\) \\{").matcher(header);
        if (!signature.matches()) return body;
        String[] parameters=signature.group(2).split(", ");
        int arity=parameters.length;
        String callee="call i32 @"+signature.group(1)+"(";
        if (body.stream().noneMatch(s->s.contains(callee))) return body;
        List<String> returns=body.stream().filter(s->s.startsWith("ret ")).distinct().limit(2).toList();
        String fixed=returns.size()==1 && returns.get(0).matches("ret i32 -?\\d+")?returns.get(0):null;
        Set<String> continuations=new HashSet<>();
        if (fixed!=null) for (int i=0;i+1<body.size();i++) {
            String line=body.get(i);
            if (line.endsWith(":") && body.get(i+1).equals(fixed))
                continuations.add("br label %"+line.substring(0,line.length()-1));
        }
        String top="p6tail"+ir.nextOptimized++;
        Map<String,String> names=new LinkedHashMap<>();
        names.put("%entry","%"+top);
        for (int i=0;i<arity;i++) names.put("%arg"+i,ir.fresh());
        List<List<String>> edges=new ArrayList<>();
        for (int i=0;i<arity;i++) edges.add(new ArrayList<>(List.of("[ %arg"+i+", %entry ]")));
        List<String> rewritten=new ArrayList<>();
        String block=top;
        int jumps=0;
        for (int pos=1;pos<body.size();pos++) {
            String line=body.get(pos);
            if (line.contains(" = alloca ")) return body;
            if (line.endsWith(":")) block=line.substring(0,line.length()-1);
            int start=line.indexOf(" = "+callee);
            if (start<0) { rewritten.add(renameValues(line,names)); continue; }
            if (pos+1>=body.size()) return body;
            String after=body.get(pos+1);
            if (!after.equals("ret i32 "+line.substring(0,start)) && !after.equals(fixed)
                    && !continuations.contains(after)) return body;
            String[] args=line.substring(start+3+callee.length(),line.length()-1).split(", ");
            if (args.length!=arity) return body;
            for (int i=0;i<arity;i++)
                edges.get(i).add("[ "+renameValues(args[i].substring(4),names)+", %"+block+" ]");
            rewritten.add("br label %"+top);
            jumps++;
            pos++;
        }
        if (jumps==0) return body;
        List<String> out=new ArrayList<>(List.of("entry:","br label %"+top,top+":"));
        for (int i=0;i<arity;i++) out.add(names.get("%arg"+i)+" = phi "+parameters[i].substring(0,3)+" "+String.join(", ",edges.get(i)));
        out.addAll(rewritten);
        return out;
    }

    List<String> localizeGlobals(List<String> body) {
        Map<String,String> slots = new LinkedHashMap<>();
        Set<String> written = new LinkedHashSet<>();
        for (String line : body) {
            if (line.contains(" = call ") && !line.contains(" @read(") && !line.contains(" @write(")
                    && !line.contains(" @__spl_pow(")) return body;
            Matcher access = GLOBAL_INT.matcher(line);
            if (!access.matches()) continue;
            slots.computeIfAbsent(access.group(1), k -> ir.temporary());
            if (line.startsWith("store ")) written.add(access.group(1));
        }
        if (slots.isEmpty()) return body;
        List<String> result = new ArrayList<>();
        result.add(body.get(0));
        slots.forEach((global, slot) -> {
            result.add(slot + " = alloca i32");
            String initial = ir.emit(result, "load i32, ptr " + global);
            result.add("store i32 " + initial + ", ptr " + slot);
        });
        for (String line : body.subList(1, body.size())) {
            Matcher access = GLOBAL_INT.matcher(line);
            if (access.matches()) line = line.substring(0, access.start(1)) + slots.get(access.group(1));
            if (line.startsWith("ret ")) for (String global : written) {
                String current = ir.temporary();
                result.add(current + " = load i32, ptr " + slots.get(global));
                result.add("store i32 " + current + ", ptr " + global);
            }
            result.add(line);
        }
        return result;
    }

    String powerHelper() {
        List<String> code=new ArrayList<>(List.of(
            "define internal i32 @p6.binary.pow(i32 %base, i32 %power) {", "entry:",
            "  %positive = icmp sgt i32 %power, 0",
            "  br i1 %positive, label %loop, label %small", "small:",
            "  %zero = icmp eq i32 %power, 0",
            "  %initial = zext i1 %zero to i32",
            "  ret i32 %initial", "loop:",
            "  %e = phi i32 [ %power, %entry ], [ %rest, %loop ]",
            "  %f0 = phi i32 [ %base, %entry ], [ %f4, %loop ]",
            "  %p0 = phi i32 [ 1, %entry ], [ %p4, %loop ]"));
        for (int i=0;i<4;i++) {
            code.add("  %bit"+i+" = and i32 %e, "+(1<<i));
            code.add("  %take"+i+" = icmp ne i32 %bit"+i+", 0");
            code.add("  %term"+i+" = select i1 %take"+i+", i32 %f"+i+", i32 1");
            code.add("  %p"+(i+1)+" = mul i32 %p"+i+", %term"+i);
            code.add("  %f"+(i+1)+" = mul i32 %f"+i+", %f"+i);
        }
        code.addAll(List.of("  %rest = lshr i32 %e, 4","  %done = icmp eq i32 %rest, 0",
                "  br i1 %done, label %exit, label %loop","exit:","  ret i32 %p4","}"));
        return String.join("\n",code)+"\n";
    }

    private String variablePower(List<String> out,String x,String e,Span range) {
        Integer base=constant(x);
        if (range.hi()<0) return "0";
        if (base!=null && base==0) {
            String zero=ir.emit(out,"icmp eq i32 "+e+", 0");
            return ir.emit(out,"zext i1 "+zero+" to i32");
        }
        if (base!=null && Integer.bitCount(Math.abs(base))==1) {
            int shift=Integer.numberOfTrailingZeros(base);
            String result="1";
            if (shift>0) {
                String n=ir.emit(out,"mul i32 "+e+", "+shift);
                String amount=ir.emit(out,"and i32 "+n+", 31");
                result=ir.emit(out,"shl i32 1, "+amount);
            }
            if (base<0) {
                String bit=ir.emit(out,"and i32 "+e+", 1");
                String odd=ir.emit(out,"icmp ne i32 "+bit+", 0");
                String negative=ir.emit(out,"sub i32 0, "+result);
                result=ir.emit(out,"select i1 "+odd+", i32 "+negative+", i32 "+result);
            }
            String check=ir.emit(out,shift==0?"icmp sge i32 "+e+", 0":
                    "icmp ult i32 "+e+", "+(1+31/shift));
            return ir.emit(out,"select i1 "+check+", i32 "+result+", i32 0");
        }
        if (range.hi()>255) return null;
        String result="1", factor=x;
        for (int mask=1;mask<=range.hi();mask*=2) {
            String bit=ir.emit(out,"and i32 "+e+", "+mask);
            String used=ir.emit(out,"icmp ne i32 "+bit+", 0");
            String term=ir.emit(out,"select i1 "+used+", i32 "+factor+", i32 1");
            result=result.equals("1")?term:ir.emit(out,"mul i32 "+result+", "+term);
            if (2*mask<=range.hi()) factor=ir.emit(out,"mul i32 "+factor+", "+factor);
        }
        if (range.lo()>=0) return result;
        String valid=ir.emit(out,"icmp sge i32 "+e+", 0");
        return ir.emit(out,"select i1 "+valid+", i32 "+result+", i32 0");
    }

    void expandPowers(Collection<BasicBlock> blocks) {
        for (BasicBlock b : blocks) {
            if (b.lines.stream().noneMatch(s->s.contains(" = call i32 @__spl_pow("))) continue;
            Map<String,Span> known=new LinkedHashMap<>();
            List<String> out = new ArrayList<>();
            for (String line : b.lines) {
                Matcher m = POWER.matcher(line);
                if (!m.matches()) {
                    int eq=line.indexOf(" = ");
                    if (eq>=0) known.put(line.substring(0,eq),Span.infer(known,line.substring(eq+3)));
                    out.add(line);
                    continue;
                }
                Integer power=constant(m.group(3));
                if (power==null) {
                    String value=variablePower(out,m.group(2),m.group(3),Span.get(known,m.group(3)));
                    out.add(value==null?line:m.group(1)+" = add i32 "+value+", 0");
                    continue;
                }
                if (power > 1024 && constant(m.group(2)) == null) {
                    out.add(line);
                    continue;
                }
                String factor = m.group(2), product = power < 0 ? "0" : "1";
                for (int n = power; n > 0; n >>>= 1) {
                    if ((n & 1) != 0) product = product.equals("1") ? factor
                            : ir.emit(out, "mul i32 " + product + ", " + factor);
                    if (n > 1) factor = ir.emit(out, "mul i32 " + factor + ", " + factor);
                }
                out.add(m.group(1) + " = add i32 " + product + ", 0");
            }
            b.lines = out;
        }
    }

    private static final Pattern QUICK_SIG=Pattern.compile("define i32 @(\\w+)\\(((?:(?:i32|ptr) %arg\\d+, )*(?:i32|ptr) %arg\\d+)\\) \\{");
    private static final Pattern QUICK_CALL=Pattern.compile("(%\\w+) = call i32 @(\\w+)\\((.+)\\)");
    private record InnerLoop(int arity,int slot,String state,String next,List<String> code,String test,
                             boolean again,String answer,boolean writes) {}
    private final Map<String,InnerLoop> shortCalls=new LinkedHashMap<>();

    void registerShortLoop(String header,String text) {
        Matcher sig=QUICK_SIG.matcher(header);
        if (!sig.matches() || text.length()>1800) return;
        List<String> body=text.lines().map(String::trim).toList();
        int n=body.size();
        if (n<8 || n>24 || !body.get(0).equals("entry:") || !body.get(2).endsWith(":")
                || !body.get(n-2).endsWith(":") || !body.get(n-1).startsWith("ret i32 ")) return;
        String h=body.get(2).replace(":",""),leave=body.get(n-2).replace(":","");
        if (!body.get(1).equals("br label %"+h)) return;
        Matcher branch=COND.matcher(body.get(n-3));
        if (!branch.matches() || !Set.of(h,leave).equals(new HashSet<>(List.of(branch.group(2),branch.group(3))))) return;
        if (body.subList(4,n-3).stream().noneMatch(line->line.startsWith(branch.group(1)+" = "))) return;
        String phi=body.get(3);
        if (!phi.contains(" = phi i32 ")) return;
        String seed=edgeValue(phi,"entry"),update=edgeValue(phi,h);
        if (seed==null || !seed.matches("%arg\\d+") || update==null || update.equals("undef")) return;
        int id=Integer.parseInt(seed.substring(4)),arity=sig.group(2).split(", ").length;
        boolean writes=false;
        for (int i=4;i<n-3;i++) {
            String line=body.get(i);
            if (line.contains(" = phi ") || line.contains("alloca ") || line.contains("call ")
                    || line.contains("undef") || line.contains("poison")
                    || (!line.contains(" = ") && !line.startsWith("store "))) return;
            writes|=line.startsWith("store ");
        }
        for (String line:body.subList(4,n)) {
            Matcher regs=REGISTER.matcher(line);
            while (regs.find()) if (regs.group().equals(seed)) return;
        }
        String answer=body.get(n-1).substring(8);
        if (answer.equals("undef") || answer.equals("poison")) return;
        shortCalls.put(sig.group(1),new InnerLoop(arity,id,phi.substring(0,phi.indexOf(" = ")),update,
                body.subList(4,n-3),branch.group(1),branch.group(2).equals(h),answer,writes));
    }

    void insertShortLoops(Map<String,BasicBlock> blocks) {
        if (shortCalls.isEmpty()) return;
        Map<String,BasicBlock> order=new LinkedHashMap<>();
        List<BasicBlock> deferred=new ArrayList<>();
        int budget=180;
        for (BasicBlock start:blocks.values()) {
            BasicBlock here=start;
            order.put(start.name,start);
            for (int i=0;i<here.lines.size();i++) {
                Matcher call=QUICK_CALL.matcher(here.lines.get(i));
                if (!call.matches()) continue;
                InnerLoop f=shortCalls.get(call.group(2));
                if (f==null || f.code.size()>budget) continue;
                String[] args=call.group(3).split(", ");
                if (args.length!=f.arity) continue;
                Map<String,String> names=new LinkedHashMap<>();
                for (int j=0;j<args.length;j++) {
                    if (!args[j].matches("(i32|ptr) (%\\w+|@global\\.\\w+|-?\\d+)")) break;
                    names.put("%arg"+j,args[j].substring(4));
                }
                if (names.size()!=args.length) continue;
                budget-=f.code.size();
                String seed=names.get("%arg"+f.slot);
                String key=Integer.toString(ir.nextOptimized++);
                BasicBlock later=new BasicBlock("p6cont"+key);
                later.lines.addAll(here.lines.subList(i+1,here.lines.size()));
                for (String dst:successors(here)) {
                    List<String> phis=blocks.get(dst).lines;
                    for (int j=0;j<phis.size() && phis.get(j).contains(" = phi ");j++)
                        phis.set(j,phis.get(j).replace(", %"+here.name+" ]",", %"+later.name+" ]"));
                }
                here.lines=new ArrayList<>(here.lines.subList(0,i));
                BasicBlock more=new BasicBlock("p6repeat"+key);
                boolean first=f.writes;
                names.put(f.state,first?seed:ir.fresh());
                for (String line:f.code) {
                    int at=line.indexOf(" = ");
                    if (at>0) names.put(line.substring(0,at),ir.fresh());
                }
                String next=renameValues(f.next,names);
                String answer=renameValues(f.answer,names);
                List<String> code=first?here.lines:more.lines;
                if (!first) {
                    here.lines.add("br label %"+more.name);
                    code.add(names.get(f.state)+" = phi i32 [ "+seed+", %"+here.name+" ], [ "+next+", %"+more.name+" ]");
                }
                for (String line:f.code) code.add(renameValues(line,names));
                code.add("br i1 "+names.get(f.test)+", label %"+(f.again?more.name:later.name)
                        +", label %"+(f.again?later.name:more.name));
                if (first) {
                    args[f.slot]="i32 "+next;
                    String r=ir.emit(more.lines,"call i32 @"+call.group(2)+"("+String.join(", ",args)+")");
                    more.lines.add("br label %"+later.name);
                    deferred.add(more);
                    later.lines.add(0,call.group(1)+" = phi i32 [ "+answer+", %"+here.name+" ], [ "+r+", %"+more.name+" ]");
                } else {
                    order.put(more.name,more);
                    later.lines.add(0,call.group(1)+" = add i32 "+answer+", 0");
                }
                order.put(later.name,later);
                here=later;
                i=0;
            }
        }
        for (BasicBlock b:deferred) order.put(b.name,b);
        blocks.clear();
        blocks.putAll(order);
    }

    record InlineFunction(List<String> parameters, List<String> lines, String result) {}

    void registerInline(String header, String body, Map<String, InlineFunction> candidates) {
        Matcher signature = Pattern.compile("define i32 @([A-Za-z_][A-Za-z0-9_]*)\\((.*)\\) \\{").matcher(header);
        if (!signature.matches()) return;
        List<String> parameters = new ArrayList<>();
        if (!signature.group(2).isEmpty()) for (String parameter : signature.group(2).split(", ")) {
            Matcher match = Pattern.compile("(?:i32|ptr) (%arg[0-9]+)").matcher(parameter);
            if (!match.matches()) return;
            parameters.add(match.group(1));
        }
        List<String> statements = new ArrayList<>();
        String result = null;
        int labels = 0;
        for (String original : body.split("\n")) {
            String line = original.trim();
            if (line.endsWith(":")) { labels++; continue; }
            if (line.startsWith("ret i32 ")) { result = line.substring(8); continue; }
            if (line.startsWith("store i32 ")) { statements.add(line); continue; }
            if (!line.contains(" = ") || (line.contains(" = call ") && !POWER.matcher(line).matches()) || line.contains(" = alloca ")
                    || line.contains(" = phi ")) return;
            statements.add(line);
        }
        if (labels == 1 && statements.size() <= 24 && result != null)
            candidates.put(signature.group(1), new InlineFunction(parameters, statements, result));
    }

    List<String> inlineCalls(String body, Map<String, InlineFunction> candidates) {
        List<String> result = new ArrayList<>();
        Map<String, String> aliases = new LinkedHashMap<>();
        int budget = 256;
        for (String original : body.split("\n")) {
            String line = original.trim();
            Matcher call = Pattern.compile("(%[A-Za-z0-9_]+) = call i32 @([A-Za-z_][A-Za-z0-9_]*)\\((.*)\\)").matcher(line);
            InlineFunction function = call.matches() ? candidates.get(call.group(2)) : null;
            if (function == null || function.lines().size() > budget) { result.add(line); continue; }
            String[] arguments = call.group(3).isEmpty() ? new String[0] : call.group(3).split(", ");
            if (arguments.length != function.parameters().size()) { result.add(line); continue; }
            Map<String, String> names = new LinkedHashMap<>();
            for (int i = 0; i < arguments.length; i++)
                names.put(function.parameters().get(i), arguments[i].substring(arguments[i].lastIndexOf(' ') + 1));
            for (String instruction : function.lines()) if (instruction.contains(" = "))
                names.put(instruction.substring(0, instruction.indexOf(" = ")), ir.fresh());
            for (String instruction : function.lines()) result.add(renameValues(instruction, names));
            aliases.put(call.group(1), renameValues(function.result(), names));
            budget -= function.lines().size();
        }
        List<String> rewritten = new ArrayList<>();
        for (String line : result) rewritten.add(ir.flow.replaceValues(line, aliases));
        return rewritten;
    }

}

final class CallSpecializer {
    private static final Pattern SIG=Pattern.compile("define i32 @(\\w+)\\((.*)\\) \\{");
    private static final Pattern CALL=Pattern.compile("%\\w+ = call i32 @(\\w+)\\((.*)\\)");
    private static final Pattern ARG=Pattern.compile("%arg\\d+");
    private record Template(String parameters,List<String> body,int fresh,Set<String> useful) {}
    private record Key(String name,Map<String,String> constants) {}
    record Copy(String symbol,String header,List<String> lines,int fresh) {}
    private final Map<String,Template> known=new LinkedHashMap<>();
    private final Map<Key,Copy> copies=new LinkedHashMap<>();
    private int remaining=360;
    private final ScalarCalls scalar;
    CallSpecializer(ScalarCalls scalar) { this.scalar=scalar; }

    Collection<Copy> generated() { return copies.values(); }

    void register(String header,List<String> lines,int fresh) {
        Matcher m=SIG.matcher(header);
        if (!m.matches() || lines.size()>75 || m.group(2).isEmpty()) return;
        Set<String> useful=new HashSet<>();
        for (String s:lines) {
            if (s.contains(" = call ") || s.contains(" = alloca ")) return;
            if (!s.contains(" = srem ") && !s.contains(" = sdiv ") && !s.contains(" = mul ")
                    && !s.contains(" = icmp ") && !s.contains(" = phi i32 ")) continue;
            Matcher arg=ARG.matcher(s);
            while (arg.find()) useful.add(arg.group());
        }
        if (!useful.isEmpty()) known.put(m.group(1),new Template(m.group(2),lines,fresh,useful));
    }

    String rewrite(String line) {
        Matcher m=CALL.matcher(line);
        if (!m.matches()) return line;
        String name=m.group(1);
        Template t=known.get(name);
        if (t==null) return line;
        String[] actual=m.group(2).split(", ");
        Map<String,String> constants=new LinkedHashMap<>();
        for (int i=0;i<actual.length;i++) {
            String key="%arg"+i;
            if (actual[i].matches("i32 -?\\d+") && t.useful.contains(key)) constants.put(key,actual[i].substring(4));
        }
        if (constants.isEmpty()) return line;
        Key key=new Key(name,constants);
        Copy copy=copies.get(key);
        if (copy==null) {
            if (t.body.size()>remaining || copies.size()>=12) return line;
            remaining-=t.body.size();
            String symbol="@p6.spec."+copies.size();
            scalar.copy(name,symbol);
            String header="define internal i32 "+symbol+"("+t.parameters+") {";
            List<String> lines=new ArrayList<>();
            for (String s:t.body) lines.add(IR.renameValues(s,constants));
            copy=new Copy(symbol,header,lines,t.fresh);
            copies.put(key,copy);
        }
        return line.replace("@"+name+"(",copy.symbol+"(");
    }
}

final class ScalarCalls {
    private static final Pattern SIGNATURE=Pattern.compile("define i32 @(\\w+)\\((.*)\\) \\{");
    private static final Pattern CALL=Pattern.compile("call i32 @([\\w.]+)\\(.*\\)");
    private final Set<String> pure=new HashSet<>(Set.of("__spl_pow"));
    private static final Pattern GLOBAL=Pattern.compile("@global\\.[\\w]+");
    private final Map<String,Set<String>> readers=new HashMap<>();
    private final Set<String> looping=new HashSet<>();

    private static String target(String rhs) {
        if (!rhs.startsWith("call i32 @") || rhs.contains("undef") || rhs.contains("poison")) return "";
        Matcher c=CALL.matcher(rhs);
        return c.matches()?c.group(1):"";
    }

    boolean accepts(String rhs) {
        return rhs.startsWith("call ") && pure.contains(target(rhs));
    }

    void copy(String name,String symbol) {
        if (pure.contains(name)) pure.add(symbol.substring(1));
        if (looping.contains(name)) looping.add(symbol.substring(1));
        if (regions.containsKey(name)) regions.put(symbol.substring(1),regions.get(name));
        if (readers.containsKey(name)) readers.put(symbol.substring(1),readers.get(name));
    }

    private void memorySummary(String name,List<String> lines) {
        Set<String> observed=new LinkedHashSet<>();
        for (String s:lines) {
            if (s.contains("store ") || s.contains("alloca ") || s.contains("undef")
                    || s.contains("poison") || s.contains("freeze ")) return;
            Matcher memory=GLOBAL.matcher(s);
            while (memory.find()) observed.add(memory.group());
            int at=s.indexOf(" = call ");
            if (at<0) continue;
            String callee=target(s.substring(at+3));
            if (callee.equals(name) || pure.contains(callee)) continue;
            if (!readers.containsKey(callee)) return;
            observed.addAll(readers.get(callee));
        }
        readers.put(name,observed);
    }

    boolean readOnly(String rhs) {
        String name=target(rhs);
        return pure.contains(name) || readers.containsKey(name);
    }

    boolean stable(String rhs,MemoryFlow memory,Collection<String> writes) {
        Set<String> globals=readers.get(target(rhs));
        if (globals==null) return false;
        if (writes.isEmpty()) return true;
        Set<String> roots=new HashSet<>(globals);
        String args=rhs.substring(rhs.indexOf('(')+1,rhs.length()-1);
        for (String arg:args.split(", ")) if (arg.startsWith("ptr ")) {
            String p=arg.substring(4);
            if (!p.matches("[%@][\\w.$]+")) return false;
            roots.add(memory.root(p));
        }
        for (String p:roots) for (String write:writes)
            if (!memory.separate(p,memory.root(write))) return false;
        return true;
    }

    void register(String header,List<String> lines) {
        Matcher signature=SIGNATURE.matcher(header);
        if (!signature.matches()) return;
        String name=signature.group(1);
        memorySummary(name,lines);
        if (signature.group(2).contains("ptr") || signature.group(2).contains("%struct.")) return;
        Region region=Region.find(lines);
        if (region!=null) regions.put(name,region);
        for (String s:lines) {
            if (s.contains("undef") || s.contains("poison")) return;
            if (s.endsWith(":") || s.startsWith("br ") || s.startsWith("ret i32 ")) continue;
            int at=s.indexOf(" = ");
            if (at<0) return;
            String rhs=s.substring(at+3);
            if (rhs.startsWith("call ")) {
                String callee=target(rhs);
                if (!callee.equals(name) && !pure.contains(callee)) return;
            } else if (!(IR.BINARY.matcher(rhs).matches() || rhs.startsWith("phi i32 ")
                    || rhs.startsWith("select i1 ") || rhs.startsWith("icmp ") || rhs.startsWith("zext ")
                    || rhs.startsWith("and ") || rhs.startsWith("or ") || rhs.startsWith("xor ")
                    || rhs.startsWith("ashr ") || rhs.startsWith("lshr "))) return;
        }
        pure.add(name);
        Set<String> labels=new HashSet<>();
        boolean cycle=false;
        for (String line:lines) {
            if (line.contains(" = call i32 @"+name+"(")) return;
            if (line.endsWith(":")) labels.add("%"+line.substring(0,line.length()-1));
            else if (line.startsWith("br ")) {
                Matcher label=IR.REGISTER.matcher(line);
                while (label.find()) cycle|=labels.contains(label.group());
            }
        }
        if (cycle) looping.add(name);
    }

    private final Map<String,Region> regions=new HashMap<>();
    private record Region(List<String> prefix,List<String> body,List<String> suffix,String output,String exit) {
        static Region find(List<String> lines) {
            if (lines.size()<9 || lines.size()>80 || !lines.get(0).equals("entry:")
                    || !lines.get(lines.size()-1).startsWith("ret i32 ")) return null;
            int start=-1,end=-1;
            boolean hasEffect=false;
            for (int i=1;i<lines.size();i++) {
                String text=lines.get(i);
                if (text.contains("undef") || text.contains("poison") || text.contains("alloca ")
                        || text.contains("call ") || text.contains("freeze ")) return null;
                hasEffect|=text.startsWith("store ") || text.contains(" = load ");
                if (text.endsWith(":")) {
                    if (!text.matches("b[0-9]+:")) return null;
                    if (start<0) start=i-1;
                    end=i;
                }
            }
            if (!hasEffect || start<1 || end<=start || !lines.get(start).startsWith("br label ")
                    || lines.get(end+1).contains(" = phi ")) return null;
            List<String> middle=lines.subList(start,end+1);
            Set<String> inside=new HashSet<>(Set.of("%entry")), live=new HashSet<>();
            boolean cycle=false;
            for (String line:middle) {
                int at=line.indexOf(" = ");
                if (at<0) {
                    if (line.endsWith(":")) inside.add("%"+line.substring(0,line.length()-1));
                    else if (!line.startsWith("br ")) return null;
                } else {
                    String rhs=line.substring(at+3);
                    if (!(rhs.startsWith("phi i32 ") || IR.BINARY.matcher(rhs).matches()
                            || rhs.startsWith("icmp ") || rhs.startsWith("select i1 ") || rhs.startsWith("zext ")
                            || rhs.startsWith("and ") || rhs.startsWith("or ") || rhs.startsWith("xor "))) return null;
                    cycle|=rhs.startsWith("phi i32 ");
                    inside.add(line.substring(0,at));
                    if (rhs.startsWith("phi i32 ")) live.add(line.substring(0,at));
                }
            }
            if (!cycle) return null;
            for (String line:middle) {
                Matcher m=IR.REGISTER.matcher(line);
                while (m.find()) if (!inside.contains(m.group()) && !m.group().matches("%arg[0-9]+")) return null;
            }
            List<String> suffix=lines.subList(end+1,lines.size());
            String output=null;
            for (String line:suffix) {
                Matcher m=IR.REGISTER.matcher(line);
                while (m.find()) if (inside.contains(m.group())) {
                    if (!live.contains(m.group()) || output!=null && !output.equals(m.group())) return null;
                    output=m.group();
                }
            }
            String last=lines.get(end);
            return output==null?null:new Region(List.copyOf(lines.subList(1,start)),List.copyOf(middle),
                    List.copyOf(suffix),output,last.substring(0,last.length()-1));
        }
    }

    private record Site(String call,long lo,long width,long bottom,long height) {
        long count() { return width*height; }
    }

    private final Map<Site,String> symbols=new LinkedHashMap<>();
    private final StringBuilder definitions=new StringBuilder();
    private int available=98304;
    String definitions() { return definitions.toString(); }

    String reuse(String line,Map<String,IR.Span> bounds) {
        int at=line.indexOf(" = call i32 @");
        if (at<0) return line;
        String call=line.substring(at+3);
        String name=target(call);
        if (!looping.contains(name) && !regions.containsKey(name)) return line;
        Map<String,String> args=new LinkedHashMap<>();
        List<String> actual=new ArrayList<>();
        long[] lower={0,0},count={1,1};
        for (String arg:call.substring(call.indexOf('(')+1,call.length()-1).split(", ")) {
            if (!arg.startsWith("i32 ")) return line;
            String x=arg.substring(4);
            if (IR.constant(x)!=null || args.containsKey(x)) continue;
            int j=args.size();
            if (j>=2 || !x.startsWith("%")) return line;
            IR.Span span=IR.Span.get(bounds,x);
            lower[j]=span.lo();
            count[j]=span.hi()-span.lo()+1;
            if (count[j]<2 || count[j]>49152) return line;
            args.put(x,j==0?"%x":"%y");
            actual.add(arg);
        }
        if (args.isEmpty() || count[0]*count[1]>49152) return line;
        Site key=new Site(IR.renameValues(call,args),lower[0],count[0],lower[1],count[1]);
        String symbol=symbols.get(key);
        if (symbol==null) {
            if (key.count()>available || symbols.size()>=8) return line;
            symbol="@p6.reuse."+symbols.size();
            available-=(int)key.count();
            symbols.put(key,symbol);
            declare(symbol,key,regions.get(name));
        }
        return line.substring(0,at)+" = call i32 "+symbol+"("+String.join(", ",actual)+")";
    }

    private void declare(String symbol,Site key,Region r) {
        String table=symbol+".values",type="["+key.count()+" x i64]";
        List<String> code=new ArrayList<>();
        String params=key.height>1?"i32 %x, i32 %y":"i32 %x";
        code.add(table+" = internal global "+type+" zeroinitializer, align 8");
        code.add("define internal i32 "+symbol+"("+params+") {");
        code.add("entry:");
        if (key.height>1) {
            code.add("%u = sub i32 %x, "+key.lo);
            code.add("%v = sub i32 %y, "+key.bottom);
            code.add("%okx = icmp ult i32 %u, "+key.width);
            code.add("%oky = icmp ult i32 %v, "+key.height);
            code.add("%in = and i1 %okx, %oky");
            code.add("%row = mul i32 %v, "+key.width);
            code.add("%off = add i32 %row, %u");
        } else {
            code.add("%off = sub i32 %x, "+key.lo);
            code.add("%in = icmp ult i32 %off, "+key.width);
        }
        code.add("br i1 %in, label %check, label %outside");
        code.add("check:");
        Map<String,String> names=new HashMap<>();
        if (r!=null) {
            String[] args=key.call.substring(key.call.indexOf('(')+1,key.call.length()-1).split(", ");
            for (int i=0;i<args.length;i++) names.put("%arg"+i,args[i].substring(4));
            for (String line:r.prefix) code.add(IR.renameValues(line,names));
            names.put("%entry","%new");
        }
        code.add("%addr = getelementptr "+type+", ptr "+table+", i32 0, i32 %off");
        code.add("%word = load i64, ptr %addr, align 8");
        code.add("%hit = icmp ne i64 %word, 0");
        code.add("br i1 %hit, label %known, label %new");
        code.add("known:");
        code.add("%value = trunc i64 %word to i32");
        code.add(r==null?"ret i32 %value":"br label %resume");
        code.add("new:");
        String result=r==null?"%result":r.output;
        if (r==null) code.add("%result = "+key.call);
        else for (String line:r.body) code.add(IR.renameValues(line,names));
        code.add("%wide = zext i32 "+result+" to i64");
        code.add("%tag = or i64 %wide, 4294967296");
        code.add("store i64 %tag, ptr %addr, align 8");
        if (r==null) code.add("ret i32 %result");
        else {
            code.add("br label %resume");
            code.add("resume:");
            code.add("%chosen = phi i32 [ %value, %known ], [ "+result+", %"+r.exit+" ]");
            names.put(r.output,"%chosen");
            for (String line:r.suffix) code.add(IR.renameValues(line,names));
        }
        code.add("outside:");
        code.add("%uncached = "+key.call);
        code.add("ret i32 %uncached");
        code.add("}");
        for (String line:code) {
            if (!line.endsWith(":") && !line.startsWith("@") && !line.startsWith("define ") && !line.equals("}"))
                definitions.append("  ");
            definitions.append(line).append('\n');
        }
        definitions.append('\n');
    }
}

final class LeafCalls {
    private static final Pattern SIG=Pattern.compile("define i32 @(\\w+)\\((i32 %arg\\d+(?:, i32 %arg\\d+){0,3})\\) \\{");
    private static final Pattern CALL=Pattern.compile("(%\\w+) = call i32 @(\\w+)\\((.+)\\)");
    private final Optimizer ir;
    LeafCalls(Optimizer ir) { this.ir=ir; }

    private boolean scalar(List<String> lines) {
        if (lines.isEmpty() || !lines.get(lines.size()-1).startsWith("ret i32 ")) return false;
        for (String s:lines.subList(0,lines.size()-1)) {
            int eq=s.indexOf(" = ");
            if (eq<0 || s.contains("undef") || s.contains("poison")) return false;
            String rhs=s.substring(eq+3);
            if (!BINARY.matcher(rhs).matches() && !COMPARE.matcher(rhs).matches()
                    && !rhs.startsWith("zext ") && !rhs.startsWith("select ")) return false;
        }
        return true;
    }

    private String inlineTree(List<String> out,List<String> body,List<String> base,
                              String condition,boolean leafTrue,int depth,Map<String,String> values,
                              String coordinate,List<String> steps) {
        values.put(condition,Boolean.toString((depth==0)==leafTrue));
        for (String line:depth==0?base:body) {
            if (line.startsWith("ret i32 ")) return renameValues(line.substring(8),values);
            Matcher call=CALL.matcher(line);
            if (call.matches()) {
                Map<String,String> args=new LinkedHashMap<>();
                String[] operands=call.group(3).split(", ");
                for (int j=0;j<operands.length;j++)
                    args.put("%arg"+j,renameValues(operands[j].substring(4),values));
                if (coordinate!=null) args.put(coordinate,steps.get(steps.size()-depth));
                values.put(call.group(1),inlineTree(out,body,base,condition,leafTrue,depth-1,args,coordinate,steps));
            } else {
                int eq=line.indexOf(" = ");
                String rhs=renameValues(line.substring(eq+3),values);
                values.put(line.substring(0,eq),ir.emit(out,rhs));
            }
        }
        throw new IllegalStateException("missing return");
    }

    private List<String> levels(List<String> lines,List<String> body,List<String> base,
                                String condition,String test,String coordinate,boolean leafTrue,
                                int first,int arity,String common,int fanout) {
        String advance=null;
        for (String line:body.subList(0,body.size()-1)) {
            if (CALL.matcher(line).matches()) continue;
            int eq=line.indexOf(" = ");
            if (eq<=0 || line.contains("undef") || line.contains("poison")) return null;
            String rhs=line.substring(eq+3);
            if (!BINARY.matcher(rhs).matches() && !COMPARE.matcher(rhs).matches()
                    && !rhs.startsWith("zext ") && !rhs.startsWith("select ")) return null;
            if (line.substring(0,eq).equals(common)) advance=rhs;
        }
        if (advance==null) return null;
        Matcher op=BINARY.matcher(advance);
        if (!op.matches() || !op.group(2).equals(coordinate)) return null;
        Integer k=constant(op.group(3));
        if (k==null || !(op.group(1).equals("add") || op.group(1).equals("sub")
                || (op.group(1).equals("sdiv") && k>=2))) return null;
        int levels=0,cost=base.size()-1,remaining=840;
        for (int width=fanout;width<=16;width*=fanout) {
            cost=body.size()-1-fanout+cost*fanout;
            if (cost>remaining) break;
            remaining-=cost;
            levels++;
        }
        if (levels<2) return null;
        List<String> result=new ArrayList<>(lines.subList(0,first));
        String key=coordinate;
        List<String> steps=new ArrayList<>();
        for (int depth=1;depth<=levels;depth++) {
            key=ir.emit(result,renameValues(advance,Map.of(coordinate,key)));
            steps.add(key);
            String testHere=ir.emit(result,renameValues(test,Map.of(coordinate,key)));
            String id=ir.fresh().substring(1);
            String take="p6leaf"+id, next="p6deep"+id;
            result.add("br i1 "+testHere+", label %"+(leafTrue?take:next)+", label %"+(leafTrue?next:take));
            result.add(take+":");
            Map<String,String> args=new LinkedHashMap<>();
            for (int j=0;j<arity;j++) args.put("%arg"+j,"%arg"+j);
            String value=inlineTree(result,body,base,condition,leafTrue,depth,args,coordinate,steps);
            result.add("ret i32 "+value);
            result.add(next+":");
        }
        result.addAll(lines.subList(first,lines.size()));
        return result;
    }

    private static final Pattern TREE=Pattern.compile("define i32 @(\\w+)\\(((?:(?:ptr|i32) %arg\\d+, ){0,4}(?:ptr|i32) %arg\\d+)\\) \\{");

    private List<Map<String,String>> childArguments(List<String> out,List<String> body,
            String function,int arity,Map<String,String> values) {
        List<Map<String,String>> all=new ArrayList<>();
        for (String line:body.subList(0,body.size()-1)) {
            int at=line.indexOf(" = ");
            if (at<0 || line.contains("alloca ") || line.contains("phi ") || line.contains("undef")
                    || line.contains("poison") || line.contains("freeze ")) return null;
            Matcher call=CALL.matcher(line);
            if (call.matches()) {
                if (!call.group(2).equals(function)) return null;
                String[] a=call.group(3).split(", ");
                if (a.length!=arity) return null;
                Map<String,String> args=new LinkedHashMap<>();
                for (int j=0;j<a.length;j++) {
                    if (!a[j].startsWith("ptr ") && !a[j].startsWith("i32 ")) return null;
                    String v=a[j].substring(4),x=values.get(v);
                    if (x==null && constant(v)==null && !v.startsWith("@global.")) return null;
                    args.put("%arg"+j,x==null?v:x);
                }
                all.add(args);
                continue;
            }
            String rhs=line.substring(at+3);
            if (rhs.startsWith("call ")) return null;
            Matcher op=BINARY.matcher(rhs);
            if (!op.matches()) continue;
            Integer distance=constant(op.group(3));
            if (!(op.group(1).equals("add") || op.group(1).equals("sub") || op.group(1).equals("mul")
                    || op.group(1).equals("shl") && distance!=null && distance>=0 && distance<32)) continue;
            String x=op.group(2),y=op.group(3);
            if ((constant(x)==null && !values.containsKey(x)) || (constant(y)==null && !values.containsKey(y))) continue;
            values.put(line.substring(0,at),ir.emit(out,renameValues(rhs,values)));
        }
        return all.size()<2 || all.size()>4?null:all;
    }

    private List<String> terminalCalls(String header,List<String> lines) {
        Matcher sig=TREE.matcher(header);
        if (!sig.matches() || lines.size()<9 || lines.size()>34 || !lines.get(0).equals("entry:")) return lines;
        Matcher br=COND.matcher(lines.get(2));
        if (!br.matches() || !lines.get(1).startsWith(br.group(1)+" = ")) return lines;
        String test=lines.get(1).substring(br.group(1).length()+3);
        Matcher cmp=COMPARE.matcher(test);
        if (!cmp.matches()) return lines;
        for (int j=2;j<=3;j++) if (constant(cmp.group(j))==null && !cmp.group(j).matches("%arg\\d+")) return lines;
        int yes=lines.indexOf(br.group(2)+":"),no=lines.indexOf(br.group(3)+":");
        int split=Math.max(yes,no);
        if (Math.min(yes,no)!=3 || yes==no) return lines;
        List<String> first=lines.subList(4,split),second=lines.subList(split+1,lines.size());
        boolean early=scalar(first);
        boolean leafTrue=early==(yes<no);
        List<String> base=early?first:second,body=early?second:first;
        if (!scalar(base) || base.size()>6 || body.isEmpty() || !body.get(body.size()-1).startsWith("ret i32 ")) return lines;
        int arity=sig.group(2).split(", ").length;
        Map<String,String> args=new LinkedHashMap<>();
        for (int j=0;j<arity;j++) args.put("%arg"+j,"%arg"+j);
        List<String> out=new ArrayList<>(lines.subList(0,(early?split:3)+1));
        List<Map<String,String>> parents=List.of(args);
        String allowed=null;
        for (int depth=1;depth<=3;depth++) {
            List<Map<String,String>> children=new ArrayList<>();
            List<String> spec=new ArrayList<>();
            for (Map<String,String> parent:parents) {
                List<Map<String,String>> c=childArguments(spec,body,sig.group(1),arity,new LinkedHashMap<>(parent));
                if (c==null) return lines;
                children.addAll(c);
            }
            if (children.size()>12 || (children.size()*base.size()+parents.size()*body.size())>144) break;
            out.addAll(spec);
            String some=null,all=null;
            for (Map<String,String> c:children) {
                String flag=ir.emit(out,renameValues(test,c));
                if (!leafTrue) flag=ir.emit(out,"xor i1 "+flag+", true");
                all=all==null?flag:ir.emit(out,"and i1 "+all+", "+flag);
                if (depth<3) some=some==null?flag:ir.emit(out,"or i1 "+some+", "+flag);
            }
            if (allowed!=null) all=ir.emit(out,"and i1 "+allowed+", "+all);
            if (some!=null) {
                String none=ir.emit(out,"xor i1 "+some+", true");
                allowed=allowed==null?none:ir.emit(out,"and i1 "+allowed+", "+none);
            }
            String take="p6term"+ir.fresh().substring(1),next="p6full"+ir.fresh().substring(1);
            out.add("br i1 "+all+", label %"+take+", label %"+next);
            out.add(take+":");
            String value=inlineTree(out,body,base,br.group(1),leafTrue,depth,new LinkedHashMap<>(args),null,null);
            out.add("ret i32 "+value);
            out.add(next+":");
            parents=children;
        }
        out.addAll(lines.subList((early?split:3)+1,lines.size()));
        return out;
    }

    List<String> expand(String header,List<String> lines) {
        if (header.contains("ptr ")) return terminalCalls(header,lines);
        Matcher sig=SIG.matcher(header);
        if (!sig.matches() || lines.size()<9 || lines.size()>35 || !lines.get(0).equals("entry:")) return lines;
        Matcher branch=COND.matcher(lines.get(2));
        if (!branch.matches() || !lines.get(1).startsWith(branch.group(1)+" = ")) return lines;
        String test=lines.get(1).substring(lines.get(1).indexOf(" = ")+3);
        Matcher cmp=COMPARE.matcher(test);
        if (!cmp.matches() || !cmp.group(2).matches("%arg\\d+") || constant(cmp.group(3))==null) return lines;
        int coordinate=Integer.parseInt(cmp.group(2).substring(4));
        int yes=lines.indexOf(branch.group(2)+":"), no=lines.indexOf(branch.group(3)+":");
        if (Math.min(yes,no)!=3 || yes==no) return lines;
        int divide=Math.max(yes,no);
        List<String> first=lines.subList(4,divide), second=lines.subList(divide+1,lines.size());
        boolean firstLeaf=scalar(first);
        List<String> base=firstLeaf?first:second, body=firstLeaf?second:first;
        if (!scalar(base) || base.size()>9 || body.isEmpty() || !body.get(body.size()-1).startsWith("ret i32 ")) return lines;
        boolean leafTrue=firstLeaf==(yes<no);
        int arity=sig.group(2).split(", ").length, calls=0, from=-1;
        String common=null;
        for (int i=0;i<body.size()-1;i++) {
            String line=body.get(i);
            if (line.endsWith(":") || line.contains("phi ") || line.contains("alloca ") || line.startsWith("br ")) return lines;
            Matcher call=CALL.matcher(line);
            if (!call.matches()) continue;
            if (!call.group(2).equals(sig.group(1))) return lines;
            String[] args=call.group(3).split(", ");
            if (args.length!=arity || !args[coordinate].startsWith("i32 ")) return lines;
            String arg=args[coordinate].substring(4);
            if (arg.equals("undef") || common!=null && !common.equals(arg)) return lines;
            if (from<0) from=i;
            common=arg;
            calls++;
        }
        if (calls<2 || calls>4) return lines;

        List<String> expanded=levels(lines,body,base,branch.group(1),test,cmp.group(2),leafTrue,
                (firstLeaf?divide:3)+1,arity,common,calls);
        if (expanded!=null) return expanded;
        int split=(firstLeaf?divide:3)+1+from;
        List<String> result=new ArrayList<>(lines.subList(0,split));
        String check=ir.emit(result,renameValues(test,Map.of(cmp.group(2),common)));
        String leaves="p6leaf"+ir.fresh().substring(1), deeper="p6deep"+ir.fresh().substring(1);
        result.add("br i1 "+check+", label %"+(leafTrue?leaves:deeper)+", label %"+(leafTrue?deeper:leaves));
        result.add(leaves+":");
        Map<String,String> local=new HashMap<>();
        for (String text:body.subList(from,body.size())) {
            String line=renameValues(text,local);
            Matcher call=CALL.matcher(line);
            if (!call.matches()) {
                int at=text.indexOf(" = ");
                if (at<0) result.add(line);
                else local.put(text.substring(0,at),ir.emit(result,line.substring(line.indexOf(" = ")+3)));
                continue;
            }
            String[] args=call.group(3).split(", ");
            Map<String,String> names=new HashMap<>();
            names.put(branch.group(1),Boolean.toString(leafTrue));
            for (int i=0;i<arity;i++) names.put("%arg"+i,args[i].substring(4));
            for (String s:base) {
                if (s.startsWith("ret i32 ")) local.put(call.group(1),renameValues(s.substring(8),names));
                else {
                    int at=s.indexOf(" = ");
                    names.put(s.substring(0,at),ir.emit(result,renameValues(s.substring(at+3),names)));
                }
            }
        }
        result.add(deeper+":");
        result.addAll(lines.subList(split,lines.size()));
        return result;
    }
}

// Cache only pure results. Check every argument on a hit and fill the entry after return.
final class RecursionCache {
    private static final Pattern SIGNATURE=Pattern.compile("define i32 @(\\w+)\\((i32 %arg\\d+(?:, i32 %arg\\d+){0,2})\\) \\{");
    private static final int SIZE=8192;
    private int count;
    private final StringBuilder tables=new StringBuilder();

    private boolean eligible(List<String> lines,String name,int arity) {
        if (lines.size()>80 || !lines.get(0).equals("entry:")) return false;
        Map<String,Integer> origin=new HashMap<>();
        Set<String> bounded=new HashSet<>();
        for (int i=0;i<arity;i++) origin.put("%arg"+i,i);
        int calls=0,most=0;
        for (String s:lines) {
            if (s.endsWith(":")) {calls=0;continue;}
            if (s.contains("alloca ") || s.contains("load ") || s.contains("store ")
                    || s.contains("undef") || s.contains("poison") || s.contains("freeze ")) return false;
            int eq=s.indexOf(" = ");
            if (eq<0) {
                if (!s.startsWith("br ") && !s.startsWith("ret i32 ")) return false;
                continue;
            }
            String rhs=s.substring(eq+3);
            if (rhs.startsWith("call ")) {
                String prefix="call i32 @"+name+"(";
                if (!rhs.startsWith(prefix)) return false;
                String[] args=rhs.substring(prefix.length(),rhs.length()-1).split(", ");
                if (args.length!=arity) return false;
                for (int i=0;i<arity;i++) {
                    if (!args[i].startsWith("i32 ")) return false;
                    String value=args[i].substring(4);
                    if (IR.constant(value)==null && !bounded.contains(value)
                            && origin.getOrDefault(value,-1)!=i) return false;
                }
                most=Math.max(most,++calls);
            } else {
                Matcher op=IR.BINARY.matcher(rhs);
                if (!op.matches()) continue;
                Integer arg=origin.get(op.group(2)), k=IR.constant(op.group(3));
                if (op.group(1).equals("srem") && k!=null && k>0 && k<=256) bounded.add(s.substring(0,eq));
                if (arg==null || k==null) continue;
                if (((op.group(1).equals("add") || op.group(1).equals("sub")) && Math.abs((long)k)<=32)
                        || (op.group(1).equals("srem") && k>0 && k<=SIZE))
                    origin.put(s.substring(0,eq),arg);
            }
        }
        return most>=2;
    }

    boolean reusableTree(String header,List<String> original) {
        Matcher m=SIGNATURE.matcher(header);
        return count<4 && m.matches() && eligible(original,m.group(1),m.group(2).split(", ").length);
    }

    String instrument(String header,List<String> original,String optimized) {
        Matcher m=SIGNATURE.matcher(header);
        if (count>=4 || !m.matches()) return optimized;
        int n=m.group(2).split(", ").length;
        if (!eligible(original,m.group(1),n)) {
            String cached=cacheLoop(optimized,false);
            if (!cached.equals(optimized) || n!=2 || !optimized.contains(" = srem i32 ")) return cached;
            String before=String.join("\n",original);
            String paired=cacheLoop(before,true);
            return paired.equals(before)?optimized:paired;
        }
        List<String> keys=new ArrayList<>(), out=new ArrayList<>();
        for (int i=0;i<n;i++) keys.add("%arg"+i);
        out.add("p6lookup:");
        lookup(out,keys,"entry",-1);
        for (String s:optimized.split("\n")) {
            if (s.startsWith("  ret i32 ")) remember(out,keys,s.substring(10));
            out.add(s);
        }
        return String.join("\n",out)+"\n";
    }

    private void lookup(List<String> out,List<String> keys,String miss,int remainder) {
        int n=keys.size();
        String global="@p6.memo."+count++;
        int capacity=remainder>=0?32768:SIZE;
        String type="["+capacity+" x ["+(n+2)+" x i32]]";
        tables.append(global+" = internal global "+type+" zeroinitializer, align 16\n");
        String hash=keys.get(0);
        if (remainder>=0) {
            String d=keys.get(1-remainder);
            out.add("  %cache.lower = sub i32 "+d+", 1");
            out.add("  %cache.twice = mul i32 %cache.lower, "+d);
            out.add("  %cache.offset = lshr i32 %cache.twice, 1");
            out.add("  %cache.hash = add i32 %cache.offset, "+keys.get(remainder));
            hash="%cache.hash";
        } else for (int i=1;i<n;i++) {
            out.add("  %cache.mul"+i+" = mul i32 "+hash+", 131");
            hash="%cache.hash"+i;
            out.add("  "+hash+" = add i32 %cache.mul"+i+", "+keys.get(i));
        }
        out.add("  %cache.slot = and i32 "+hash+", "+(capacity-1));
        out.add("  %cache.p0 = getelementptr "+type+", ptr "+global+", i32 0, i32 %cache.slot, i32 0");
        if (n==2) {
            out.add("  %cache.lo = zext i32 "+keys.get(0)+" to i64");
            out.add("  %cache.hi = zext i32 "+keys.get(1)+" to i64");
            out.add("  %cache.top = shl i64 %cache.hi, 32");
            out.add("  %cache.key = or i64 %cache.top, %cache.lo");
            out.add("  %cache.p2 = getelementptr i32, ptr %cache.p0, i64 2");
            out.add("  %cache.prior = load i64, ptr %cache.p0, align 8");
            out.add("  %cache.data = load i64, ptr %cache.p2, align 8");
            out.add("  %cache.ok0 = icmp eq i64 %cache.key, %cache.prior");
            out.add("  %cache.ok1 = icmp ne i64 %cache.data, 0");
            out.add("  %cache.ok2 = and i1 %cache.ok0, %cache.ok1");
            out.add("  br i1 %cache.ok2, label %p6hit, label %"+miss);
            out.add("p6hit:");
            out.add("  %cache.value = trunc i64 %cache.data to i32");
            out.add("  ret i32 %cache.value");
            return;
        }
        for (int i=1;i<n+2;i++)
            out.add("  %cache.p"+i+" = getelementptr i32, ptr %cache.p0, i64 "+i);
        out.add("  %cache.tag = load i32, ptr %cache.p"+n);
        out.add("  %cache.ok0 = icmp eq i32 %cache.tag, 1");
        for (int i=0;i<n;i++) {
            out.add("  %cache.k"+i+" = load i32, ptr %cache.p"+i);
            out.add("  %cache.eq"+i+" = icmp eq i32 %cache.k"+i+", "+keys.get(i));
            out.add("  %cache.ok"+(i+1)+" = and i1 %cache.ok"+i+", %cache.eq"+i);
        }
        out.add("  br i1 %cache.ok"+n+", label %p6hit, label %"+miss);
        out.add("p6hit:");
        out.add("  %cache.value = load i32, ptr %cache.p"+(n+1));
        out.add("  ret i32 %cache.value");
    }

    private void remember(List<String> out,List<String> keys,String answer) {
        int n=keys.size();
        if (n==2) {
            out.add("  store i64 %cache.key, ptr %cache.p0, align 8");
            String name="%cache.saved"+out.size();
            out.add("  "+name+" = zext i32 "+answer+" to i64");
            out.add("  "+name+".valid = or i64 "+name+", 4294967296");
            out.add("  store i64 "+name+".valid, ptr %cache.p2, align 8");
            return;
        }
        for (int i=0;i<n;i++) out.add("  store i32 "+keys.get(i)+", ptr %cache.p"+i);
        out.add("  store i32 "+answer+", ptr %cache.p"+(n+1));
        out.add("  store i32 1, ptr %cache.p"+n);
    }

    boolean outline(Map<String,BasicBlock> blocks,BasicBlock head) {
        int n=head.lines.size()-2;
        if (count>=4 || blocks.size()<=4 || n<1 || n>3 || head.predecessors.size()!=2) return false;
        Matcher branch=COND.matcher(terminator(head));
        if (!branch.matches() || branch.group(2).equals(branch.group(3))) return false;
        BasicBlock body=blocks.get(branch.group(2));
        if (body==head || body.predecessors.size()!=1 || !head.predecessors.contains(body)
                || body.lines.size()>6 || !terminator(body).equals("br label %"+head.name)
                || body.lines.stream().noneMatch(s->s.contains(" = srem i32 "))) return false;
        BasicBlock pre=head.predecessors.get(head.predecessors.get(0)==body?1:0);
        if (pre==head || pre.name.equals("entry") || !terminator(pre).equals("br label %"+head.name)) return false;
        Set<String> states=new LinkedHashSet<>(), defs=new HashSet<>();
        List<String> signature=new ArrayList<>(), args=new ArrayList<>();
        List<String> code=new ArrayList<>(List.of("entry:","  br label %"+head.name,head.name+":"));
        for (int i=0;i<n;i++) {
            String phi=head.lines.get(i);
            if (!phi.contains(" = phi i32 ")) return false;
            String key=phi.split(" = ")[0], seed=edgeValue(phi,pre.name), feedback=edgeValue(phi,body.name);
            if (seed==null || feedback==null || seed.equals("undef")) return false;
            states.add(key);
            signature.add("i32 %arg"+i);
            args.add("i32 "+seed);
            code.add("  "+key+" = phi i32 [ %arg"+i+", %entry ], [ "+feedback+", %"+body.name+" ]");
        }
        defs.addAll(states);
        defs.add(branch.group(1));
        code.add("  "+head.lines.get(n));
        code.add("  br i1 "+branch.group(1)+", label %"+body.name+", label %p6done");
        code.add(body.name+":");
        for (String line:body.lines) {
            if (line.contains(" = ")) defs.add(line.split(" = ")[0]);
            code.add("  "+line);
        }
        String output=null;
        Pattern registers=Pattern.compile("%[A-Za-z_.$][A-Za-z0-9_.$]*");
        for (BasicBlock other:blocks.values()) {
            if (other==head || other==body) continue;
            for (String line:other.lines) {
                Matcher uses=registers.matcher(line);
                while (uses.find()) if (defs.contains(uses.group())) {
                    if (!states.contains(uses.group()) || output!=null && !output.equals(uses.group())) return false;
                    output=uses.group();
                }
            }
        }
        if (output==null) return false;
        code.add("p6done:");
        code.add("  ret i32 "+output);
        String original=String.join("\n",code)+"\n", symbol="@p6.loop."+count;
        String transformed=cacheLoop(original,false);
        if (transformed.equals(original)) return false;
        tables.append("define internal i32 ").append(symbol).append("(")
                .append(String.join(", ",signature)).append(") {\n").append(transformed).append("}\n");
        head.lines=new ArrayList<>(List.of(output+" = call i32 "+symbol+"("+String.join(", ",args)+")",
                "br label %"+branch.group(3)));
        blocks.remove(body.name);
        return true;
    }

    private boolean translated(String value,String origin,BasicBlock body) {
        if (value.equals(origin)) return true;
        for (String line:body.lines) if (line.startsWith(value+" = ")) {
            Matcher op=BINARY.matcher(line.substring(value.length()+3));
            if (!op.matches() || !op.group(2).equals(origin)) return false;
            Integer k=constant(op.group(3));
            return k!=null && Math.abs((long)k)<=32 && (op.group(1).equals("add") || op.group(1).equals("sub"));
        }
        return false;
    }

    private String cacheLoop(String original,boolean requirePair) {
        if (!original.contains(" = srem i32 ") || original.contains("undef") || original.length()>1600) return original;
        Map<String,BasicBlock> blocks=new LinkedHashMap<>();
        BasicBlock current=null;
        for (String s:original.split("\n")) {
            if (s.endsWith(":")) {
                current=new BasicBlock(s.substring(0,s.length()-1));
                blocks.put(current.name,current);
            } else current.lines.add(s.trim());
        }
        BasicBlock entry=blocks.get("entry");
        if (blocks.size()!=4 || entry.lines.size()!=1 || !terminator(entry).startsWith("br label %")) return original;
        BasicBlock header=blocks.get(terminator(entry).substring(10));
        int arity=header.lines.size()-2;
        if (arity<1 || arity>3) return original;
        Matcher branch=COND.matcher(terminator(header));
        if (!branch.matches()) return original;
        BasicBlock body=blocks.get(branch.group(2)), done=blocks.get(branch.group(3));
        if (body==header || !terminator(body).equals("br label %"+header.name) || body.lines.size()>6
                || done.lines.size()!=1 || !terminator(done).startsWith("ret i32 ")) return original;
        List<String> states=new ArrayList<>(), updates=new ArrayList<>();
        Map<String,String> names=new HashMap<>();
        for (String line:header.lines.subList(0,arity)) {
            if (!line.contains(" = phi i32 ")) return original;
            String state=line.split(" = ")[0], init=edgeValue(line,"entry"), update=edgeValue(line,body.name);
            if (init==null || update==null) return original;
            states.add(state);
            names.put(state,init);
            updates.add(update);
        }
        String result=terminator(done).substring(8);
        String condition=header.lines.get(arity);
        if (!states.contains(result) || !condition.startsWith(branch.group(1)+" = ")) return original;
        String test=condition.substring(condition.indexOf(" = ")+3);
        Matcher cmp=COMPARE.matcher(test);
        if (!cmp.matches() || !states.contains(cmp.group(2)) || constant(cmp.group(3))==null) return original;
        List<String> out=new ArrayList<>(List.of("entry:","  %cache.test = "+renameValues(test,names),
                "  br i1 %cache.test, label %p6lookup, label %p6base",
                "p6base:","  ret i32 "+names.get(result),"p6lookup:"));
        boolean reduction=false;
        String residual=null, divisor=null, dividend=null;
        int id=0;
        for (String line:body.lines.subList(0,body.lines.size()-1)) {
            int at=line.indexOf(" = ");
            if (at<0) return original;
            String rhs=line.substring(at+3);
            Matcher m=BINARY.matcher(rhs);
            if (!m.matches()) return original;
            for (String v:List.of(m.group(2),m.group(3))) if (constant(v)==null && !names.containsKey(v)) return original;
            if (m.group(1).equals("srem") && states.contains(m.group(3))) {
                reduction=true;
                residual=line.substring(0,at);
                divisor=m.group(3);
                dividend=m.group(2);
            }
            String dest="%cache.next"+id++;
            out.add("  "+dest+" = "+renameValues(rhs,names));
            names.put(line.substring(0,at),dest);
        }
        if (!reduction) return original;
        List<String> keys=new ArrayList<>();
        for (String update:updates) {
            if (!names.containsKey(update)) return original;
            keys.add(names.get(update));
        }
        int rem=states.indexOf(divisor);
        if (arity!=2 || rem<0 || !translated(updates.get(rem),residual,body)
                || !translated(updates.get(1-rem),divisor,body)) rem=-1;
        String a=rem<0?null:names.get(states.get(1-rem)), b=names.get(divisor);
        boolean contract=rem>=0 && translated(dividend,states.get(1-rem),body) && cmp.group(2).equals(divisor)
                && (cmp.group(1).equals("ne") || cmp.group(1).equals("sgt")) && cmp.group(3).equals("0")
                && a!=null && b!=null && a.startsWith("%") && b.startsWith("%") && !a.equals(b);
        if (requirePair && !contract) return original;
        if (contract) {
            Map<String,String> joint=Map.of(a,"%join.a",b,"%join.b");
            out.replaceAll(line->renameValues(line,joint));
            keys.replaceAll(k->joint.getOrDefault(k,k));
        }
        String credit="@p6.credit."+count;
        tables.append(credit+" = internal global i32 2048\n");
        out.addAll(1,List.of("  %cache.credit = load i32, ptr "+credit,
                "  %cache.enabled = icmp ne i32 %cache.credit, 0",
                "  br i1 %cache.enabled, label %p6warm, label %p6cold","p6warm:"));
        if (contract) out.addAll(5,List.of(
                "  %join.a = phi i32 [ "+a+", %entry ], [ %prior.a, %p6cold ]",
                "  %join.b = phi i32 [ "+b+", %entry ], [ %prior.b, %p6cold ]"));
        lookup(out,keys,header.name,rem);
        if (!contract) out.addAll(out.size()-1,List.of("  %cache.more = add i32 %cache.credit, 7",
                "  %cache.cap = icmp ult i32 %cache.more, 2048",
                "  %cache.reward = select i1 %cache.cap, i32 %cache.more, i32 2048",
                "  store i32 %cache.reward, ptr "+credit));
        out.add(header.name+":");
        for (int i=0;i<arity;i++) out.add("  "+states.get(i)+" = phi i32 [ "+keys.get(i)+", %p6lookup ], [ "
                +updates.get(i)+", %"+body.name+" ]");
        out.add("  "+condition);
        out.add("  "+terminator(header));
        out.add(body.name+":");
        for (String line:body.lines) out.add("  "+line);
        out.add(done.name+":");
        remember(out,keys,result);
        if (contract) {
            out.add("  %cache.evict = and i1 %cache.enabled, %cache.ok1");
            out.add("  %cache.cost = zext i1 %cache.evict to i32");
            out.add("  %cache.less = sub i32 %cache.credit, %cache.cost");
        } else out.add("  %cache.less = sub i32 %cache.credit, 1");
        out.add("  store i32 %cache.less, ptr "+credit);
        out.add("  "+terminator(done));
        if (contract) {
            Map<String,String> step=new LinkedHashMap<>();
            step.put(states.get(1-rem),"%prior.a");
            step.put(states.get(rem),"%prior.b");
            List<String> continuation=body.lines.subList(0,body.lines.size()-1);

            for (String line:continuation) step.put(line.substring(0,line.indexOf(" = ")),"%prior.v"+step.size());
            out.addAll(List.of("p6cold:",
                    "  %prior.a = phi i32 [ "+a+", %entry ], [ "+step.get(updates.get(1-rem))+", %contract ]",
                    "  %prior.b = phi i32 [ "+b+", %entry ], [ "+step.get(updates.get(rem))+", %contract ]",
                    "  %prior.large = icmp sgt i32 %prior.b, 255",
                    "  br i1 %prior.large, label %contract, label %p6warm",
                    "contract:"));
            for (String line:continuation) out.add("  "+renameValues(line,step));
            out.add("  br label %p6cold");
            return String.join("\n",out)+"\n";
        }
        Map<String,String> cold=new HashMap<>();
        cold.put("%entry","%p6cold");
        for (BasicBlock block:blocks.values()) {
            if (block!=entry) cold.put("%"+block.name,"%p6cold."+block.name);
            for (String line:block.lines) {
                int at=line.indexOf(" = ");
                if (at>=0) cold.put(line.substring(0,at),"%cold."+line.substring(1,at));
            }
        }
        for (BasicBlock block:blocks.values()) {
            out.add(cold.get("%"+block.name).substring(1)+":");
            for (String line:block.lines) out.add("  "+renameValues(line,cold));
        }
        return String.join("\n",out)+"\n";
    }

    String definitions() { return tables.toString(); }
}
