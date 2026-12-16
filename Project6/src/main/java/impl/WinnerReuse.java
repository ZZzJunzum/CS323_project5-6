package impl;

import java.util.*;
import java.util.regex.*;
import static impl.IR.*;

// Reuse a previous extremum only while the winning candidate is still valid.
final class WinnerReuse {
    private final Optimizer ir;
    WinnerReuse(Optimizer ir) { this.ir=ir; }
    private static final Pattern FIXED=Pattern.compile("(%\\w+) = getelementptr (\\[\\d+ x i32\\]), ptr (%\\w+), i32 0, i32 (%\\w+)");

    private record Carry(BasicBlock outer,BasicBlock start,String value,String cell,String score,String array) {}

    private Carry tracked(Map<String,BasicBlock> blocks,Loop l,Winner w,BasicBlock exit) {
        BasicBlock pre=l.before();
        if (pre.predecessors.size()!=1 || exit==null || exit.predecessors.size()!=1
                || exit.predecessors.get(0)!=l.head()) return null;
        BasicBlock outer=pre.predecessors.get(0),entry=blocks.get("entry");
        if (outer.predecessors.size()!=2 || !outer.predecessors.contains(exit) || entry==null
                || !terminator(exit).equals("br label %"+outer.name)) return null;
        BasicBlock start=outer.predecessors.get(outer.predecessors.get(0)==exit?1:0);
        if (new HashSet<>(List.of(pre,l.head(),l.body(),exit,outer,start)).size()!=6) return null;
        String cell=null,address=null,array=null,score=null;
        for (String line:l.instructions()) {
            if (line.startsWith("store ") || line.contains("call ") || line.contains("alloca ")
                    || line.contains("undef") || line.contains("poison")) return null;
            Matcher ptr=FIXED.matcher(line),read=READ32.matcher(line);
            if (ptr.matches() && ptr.group(4).equals(l.index())) {
                if (address!=null || !entry.lines.contains(ptr.group(3)+" = alloca "+ptr.group(2))) return null;
                address=ptr.group(1);
                array="getelementptr "+ptr.group(2)+", ptr "+ptr.group(3)+", i32 0, i32 ";
            }
            if (read.matches()) {
                if (!read.group(2).equals(address) || cell!=null) return null;
                cell=read.group(1);
            }
            if (line.startsWith(w.candidate()+" = ")) score=line.substring(w.candidate().length()+3);
        }
        if (cell==null || score==null) return null;
        if (w.candidate().equals(cell)) {
            if (l.instructions().size()!=6) return null;
            score=null;
        } else {
            if (l.instructions().size()!=7) return null;
            Matcher op=BINARY.matcher(score);
            if (!op.matches() || !(op.group(1).equals("add") || op.group(1).equals("sub"))) return null;
            String other=cell.equals(op.group(2))?op.group(3):cell.equals(op.group(3))?op.group(2):null;
            if (other==null || !(other.equals(l.index()) || constant(other)!=null)) return null;
        }
        String dest=null,value=null;
        for (BasicBlock b:List.of(outer,pre,exit)) for (String line:b.lines) {
            if (line.contains("call ") || line.contains("atomic") || line.contains("alloca ")
                    || line.contains(" = phi ptr ") || line.contains("poison") || line.contains("undef")) return null;
            if (b==exit && line.endsWith(" = "+array+w.position()))
                dest=line.substring(0,line.indexOf(" = "));
            if (!line.startsWith("store ")) continue;
            Matcher put=WRITE32.matcher(line);
            if (b!=exit || value!=null || !put.matches() || !put.group(2).equals(dest)) return null;
            value=put.group(1);
        }
        return value==null?null:new Carry(outer,start,value,cell,score,array);
    }

    private static String carried(String name,String seed,BasicBlock from,String next,BasicBlock tail) {
        return name+" = phi i32 [ "+seed+", %"+from.name+" ], [ "+next+", %"+tail.name+" ]";
    }

    private boolean treeUsed;
    private final class PartialRanks {
        private static final int GROUP=8;
        private final int first,step,count,groups;
        private final Loop l;
        private final Winner w;
        private final Carry r;
        private final boolean minimum,invert;
        private final String type;
        private String storage;
        private List<String> out;

        PartialRanks(Loop l,Winner w,Carry r,int first,int step,int count) {
            this.l=l;
            this.w=w;
            this.r=r;
            this.first=first;
            this.step=step;
            this.count=count;
            groups=(count-1)/GROUP+1;
            type="["+(groups*2)+" x i64]";
            minimum=w.predicate().equals("slt");
            invert=(step<0)^(minimum==w.last());
        }
        private String emit(String rhs) { return ir.emit(out,rhs); }

        private String pointer(String i) {
            return emit("getelementptr "+type+", ptr "+storage+", i32 0, i32 "+i);
        }

        private String prefer(String a,String b) {
            String win=emit("icmp "+w.predicate()+" i64 "+a+", "+b);
            return emit("select i1 "+win+", i64 "+a+", i64 "+b);
        }

        private String entry(String ordinal) {
            String pos=ordinal;
            if (step!=1) pos=emit("mul i32 "+pos+", "+step);
            if (first!=0) pos=emit("add i32 "+pos+", "+first);
            String ptr=emit(r.array+pos);
            String v=emit("load i32, ptr "+ptr);
            if (r.score!=null) v=emit(renameValues(r.score,Map.of(l.index(),pos,r.cell,v)));
            String rank=invert?emit("xor i32 "+pos+", -1"):pos;
            String hi=emit("sext i32 "+v+" to i64");
            String top=emit("shl i64 "+hi+", 32");
            String lo=emit("zext i32 "+rank+" to i64");
            return emit("or i64 "+top+", "+lo);
        }

        private String group(String id) {
            String base=emit("mul i32 "+id+", "+GROUP);
            List<String> terms=new ArrayList<>();
            for (int k=0;k<GROUP;k++) {
                String j=k==0?base:emit("add i32 "+base+", "+k);
                if (count%GROUP!=0 && k>=count%GROUP) {
                    String valid=emit("icmp ult i32 "+j+", "+count);
                    j=emit("select i1 "+valid+", i32 "+j+", i32 "+(count-1));
                }
                terms.add(entry(j));
            }
            for (int width=1;width<GROUP;width*=2)
                for (int a=0;a<GROUP;a+=2*width)
                    terms.set(a,prefer(terms.get(a),terms.get(a+width)));
            return terms.get(0);
        }

        private void publish(BasicBlock exit,BasicBlock finish,String key,int after,String test,
                             String previous,String score,String bound) {
            out=finish.lines;
            String hi=emit("ashr i64 "+key+", 32");
            String actual=emit("trunc i64 "+hi+" to i32");
            String where=emit("trunc i64 "+key+" to i32");
            if (invert) where=emit("xor i32 "+where+", -1");
            out.add("br label %"+l.head().name);
            out=l.head().lines;
            out.clear();
            String v=ir.fresh(),p=ir.fresh(),limit=ir.fresh();
            out.add(carried(v,score,l.before(),actual,finish));
            out.add(carried(p,previous,l.before(),where,finish));
            out.add(carried(limit,bound,l.before(),actual,finish));
            String init=l.initial().get(w.value());
            String op=w.last()?(minimum?"sle":"sge"):w.predicate();
            String take=emit("icmp "+op+" i32 "+v+", "+init);
            out.add(w.value()+" = select i1 "+take+", i32 "+v+", i32 "+init);
            out.add(w.position()+" = select i1 "+take+", i32 "+p+", i32 "+l.initial().get(w.position()));
            out.add(l.index()+" = add i32 "+after+", 0");
            out.add(test+" = icmp eq i32 0, 1");
            out.add("br label %"+exit.name);

            out=exit.lines;
            String edge=out.remove(out.size()-1);
            String next=r.value;
            if (r.score!=null) next=emit(renameValues(r.score,Map.of(r.cell,next,l.index(),p)));
            String fail=minimum?"1":"-1";
            String candidate=emit("select i1 "+take+", i32 "+next+", i32 "+fail);
            String threshold=emit("select i1 "+take+", i32 "+limit+", i32 0");
            out.add(edge);
            r.outer.lines.add(0,carried(score,fail,r.start,candidate,exit));
            r.outer.lines.add(0,carried(bound,"0",r.start,threshold,exit));
        }

        BasicBlock expand(Map<String,BasicBlock> blocks,BasicBlock exit,int after) {
            BasicBlock pre=l.before(),build=block("p6tiles"),up=block("p6parents");
            String test=l.condition();
            storage=ir.fresh();
            blocks.get("entry").lines.add(0,storage+" = alloca "+type+", align 16");
            String fresh=ir.fresh(),previous=ir.fresh();
            r.outer.lines.add(0,fresh+" = phi i1 [ true, %"+r.start.name+" ], [ false, %"+exit.name+" ]");
            r.outer.lines.add(0,carried(previous,Integer.toString(first),r.start,w.position(),exit));
            out=pre.lines;
            out.remove(out.size()-1);
            String delta=emit("sub i32 "+(step>0?previous+", "+first:first+", "+previous));
            String within=emit("icmp ule i32 "+delta+", "+((count-1L)*Math.abs(step)));
            String safe=emit("select i1 "+within+", i32 "+delta+", i32 0");
            String dirty=emit("udiv i32 "+safe+", "+(GROUP*Math.abs(step)));
            String score=ir.fresh(),bound=ir.fresh();
            String weak=minimum?"sle":"sge";
            String beats=emit("icmp "+weak+" i32 "+score+", "+bound);
            String against=w.last()?weak:w.predicate();
            String chosen=emit("icmp "+against+" i32 "+score+", "+l.initial().get(w.value()));
            String cached=emit("and i1 "+beats+", "+chosen);
            out.add("br i1 "+cached+", label %"+l.head().name+", label %"+build.name);

            out=build.lines;
            String id=ir.fresh(),next=ir.fresh();
            out.add(carried(id,dirty,pre,next,build));
            String slot=emit("add i32 "+id+", "+groups);
            String top=group(id);
            out.add("store i64 "+top+", ptr "+pointer(slot));
            out.add(next+" = add i32 "+id+", 1");
            String parent=emit("lshr i32 "+slot+", 1");
            String start=emit("select i1 "+fresh+", i32 "+(groups-1)+", i32 "+parent);
            String more=emit("icmp ult i32 "+next+", "+groups);
            String again=emit("and i1 "+fresh+", "+more);
            out.add("br i1 "+again+", label %"+build.name+", label %"+up.name);
            out=up.lines;
            String node=ir.fresh(),prior=ir.fresh();
            out.add(carried(node,start,build,prior,up));
            String left=emit("shl i32 "+node+", 1");
            String right=emit("add i32 "+left+", 1");
            String x=emit("load i64, ptr "+pointer(left));
            String y=emit("load i64, ptr "+pointer(right));
            String answer=prefer(x,y);
            out.add("store i64 "+answer+", ptr "+pointer(node));
            String below=emit("sub i32 "+node+", 1");
            String above=emit("lshr i32 "+node+", 1");
            out.add(prior+" = select i1 "+fresh+", i32 "+below+", i32 "+above);
            String loop=emit("icmp ugt i32 "+node+", 1");
            BasicBlock finish=block("p6resolved");
            out.add("br i1 "+loop+", label %"+up.name+", label %"+finish.name);
            publish(exit,finish,answer,after,test,previous,score,bound);
            blocks.put(finish.name,finish);
            blocks.remove(l.body().name);
            blocks.put(build.name,build);
            blocks.put(up.name,up);
            treeUsed=true;
            return l.head();
        }
    }

    private BasicBlock block(String prefix) {
        return new BasicBlock(prefix+ir.fresh().substring(1));
    }

    private record Finish(Map<String,String> state,List<String> body,String cmp,
                          String limit,boolean minimum,String stateKey,int modulus) {}
    private Finish finishPlan(Loop l,Winner w,Carry r,BasicBlock exit) {
        boolean minimum=w.predicate().equals("slt");
        String input=l.initial().get(w.value());
        Integer bound=constant(input);
        String key=null;
        if (bound==null) {
            for (String line:l.before().lines) if (line.startsWith(input+" = srem i32 ")) {
                Matcher op=BINARY.matcher(line.substring(input.length()+3));
                if (!op.matches()) return null;
                Integer d=constant(op.group(3));
                if (d==null || d<2 || d>64) return null;
                bound=minimum?d-1:1-d;
                key=op.group(2);
            }
            if (bound==null) return null;
        }
        Span range=ir.vectors.loadRange(w.candidate());
        if (minimum?range.hi()<bound:range.lo()>bound) return null;
        BasicBlock parent=r.outer;
        Matcher branch=COND.matcher(terminator(parent));
        if (!branch.matches() || !branch.group(2).equals(l.before().name)
                || branch.group(3).equals(l.before().name) || parent.lines.size()<3) return null;
        String cmp=parent.lines.get(parent.lines.size()-2);
        if (!cmp.startsWith(branch.group(1)+" = icmp ")) return null;
        Map<String,String> state=new LinkedHashMap<>();
        for (int i=0;i+2<parent.lines.size();i++) {
            String line=parent.lines.get(i);
            int end=line.indexOf(" = phi i32 ");
            String next=edgeValue(line,exit.name);
            if (end<0 || next==null) return null;
            state.put(line.substring(0,end),next);
        }
        List<String> lines=new ArrayList<>();
        for (BasicBlock b:List.of(l.before(),exit)) for (int i=0;i+1<b.lines.size();i++) {
            String line=b.lines.get(i);
            if (line.contains(" = phi ") || lines.size()>=48) return null;
            lines.add(line);
        }
        int modulus=0;
        String next=key==null?null:state.get(key);
        if (next!=null) for (String line:lines) if (line.startsWith(next+" = srem i32 ")) {
            Matcher op=BINARY.matcher(line.substring(next.length()+3));
            if (!op.matches()) break;
            Integer d=constant(op.group(3));
            if (d==null || d<2) break;
            Map<String,Span> env=new HashMap<>();
            Span restricted=minimum?new Span(1L-d,0):new Span(0,d-1L);
            env.put(key,restricted);
            env.put(w.position(),Span.get(env,l.initial().get(w.position())));
            for (String action:lines) {
                int at=action.indexOf(" = ");
                if (at>0) env.put(action.substring(0,at),Span.infer(env,action.substring(at+3)));
            }
            Span out=Span.get(env,next);
            if (out.lo()>=restricted.lo() && out.hi()<=restricted.hi()) modulus=d;
            break;
        }
        return new Finish(state,lines,cmp.substring(cmp.indexOf(" = ")+3),bound.toString(),minimum,key,modulus);
    }

    private void finish(Map<String,BasicBlock> blocks,Loop l,Winner w,Carry r,BasicBlock exit,
                        Finish plan,String best,int after) {
        BasicBlock guard=block("p6settled"),work=block("p6repeat");
        Map<String,String> m=new LinkedHashMap<>();
        for (String name:plan.state.keySet()) m.put(name,ir.fresh());
        for (String line:plan.body) {
            int at=line.indexOf(" = ");
            if (at>0) m.put(line.substring(0,at),ir.fresh());
        }
        m.put(w.position(),l.initial().get(w.position()));
        m.put(w.value(),renameValues(l.initial().get(w.value()),m));
        m.put(l.index(),Integer.toString(after));
        m.put(l.condition(),"false");
        for (var e:plan.state.entrySet())
            guard.lines.add(carried(m.get(e.getKey()),e.getValue(),exit,renameValues(e.getValue(),m),work));
        String more=ir.emit(guard.lines,renameValues(plan.cmp,m));
        guard.lines.add("br i1 "+more+", label %"+work.name+", label %"+r.outer.name);
        for (String line:plan.body) work.lines.add(renameValues(line,m));
        work.lines.add("br label %"+guard.name);
        for (int i=0;i+2<r.outer.lines.size();i++) {
            String line=r.outer.lines.get(i);
            String key=line.substring(0,line.indexOf(" = "));
            String value=m.getOrDefault(key,edgeValue(line,r.start.name));
            r.outer.lines.set(i,line+", [ "+value+", %"+guard.name+" ]");
        }
        String cmp=plan.minimum?(w.last()?"sgt":"sge"):(w.last()?"slt":"sle");
        exit.lines.remove(exit.lines.size()-1);
        String done=ir.emit(exit.lines,"icmp "+cmp+" i32 "+best+", "+plan.limit);
        if (plan.modulus!=0) {
            String start=plan.stateKey;
            if (plan.minimum)
                start=ir.emit(exit.lines,"add i32 "+start+", "+(plan.modulus-1));
            String sign=ir.emit(exit.lines,"icmp ult i32 "+start+", "+plan.modulus);
            String zero=ir.emit(exit.lines,"icmp "+cmp+" i32 "+best+", 0");
            String extra=ir.emit(exit.lines,"and i1 "+sign+", "+zero);
            done=ir.emit(exit.lines,"or i1 "+done+", "+extra);
        }
        exit.lines.add("br i1 "+done+", label %"+guard.name+", label %"+r.outer.name);
        blocks.put(guard.name,guard);
        blocks.put(work.name,work);
    }

    BasicBlock split(Map<String,BasicBlock> blocks,Loop l,BasicBlock exit,int step,boolean inclusive) {
        if (step==0 || step==Integer.MIN_VALUE || l.instructions().size()>7) return null;
        int first=constant(l.start()),end=constant(l.limit());
        long distance=(step>0?(long)end-first:(long)first-end)+(inclusive?1:0);
        if (distance<=0 || first<0) return null;
        long count=(distance-1)/Math.abs(step)+1;
        long after=first+count*step,last=after-step;
        if (count<3 || count>Integer.MAX_VALUE || after<Integer.MIN_VALUE
                || after>Integer.MAX_VALUE || last<0) return null;
        Winner w=ir.vectors.indexedExtremum(l,step<0);
        if (w==null) return null;
        Carry r=tracked(blocks,l,w,exit);
        if (r==null) return null;
        if (!treeUsed && count>=512 && (count>=2048 || constant(r.value)==null) && count<=131072L)
            return new PartialRanks(l,w,r,first,step,(int)count).expand(blocks,exit,(int)after);
        boolean displaced=ir.vectors.firstWins(l,w);
        Integer seed=constant(l.initial().get(w.position()));
        boolean separate=seed!=null && (seed<Math.min(first,last) || seed>Math.max(first,last));
        Finish closure=!displaced && separate && count<=96 && r.score==null
                && (count>=5 || constant(l.initial().get(w.value()))!=null)
                ?finishPlan(l,w,r,exit):null;
        if (closure==null && (!displaced && count<9 || count<6 && constant(r.value)!=null)) return null;
        ir.vectors.forwardWinner(l,w,exit,displaced);
        BasicBlock pre=l.before(),join=l.head(),body=l.body();
        BasicBlock begin=block("p6refresh"),miss=block("p6rescan");
        boolean minimum=w.predicate().equals("slt");
        String weak=minimum?"sle":"sge";
        String fail=minimum?"1":"-1";
        String previous=ir.fresh(),position=ir.fresh(),bound=ir.fresh();
        pre.lines.remove(pre.lines.size()-1);
        String ready=ir.emit(pre.lines,"icmp "+weak+" i32 "+previous+", "+bound);
        pre.lines.add("br i1 "+ready+", label %"+join.name+", label %"+begin.name);
        begin.lines.add("br label %"+miss.name);

        Map<String,String> local=new LinkedHashMap<>();
        for (String k:l.initial().keySet()) local.put(k,ir.fresh());
        String test=l.condition();
        local.put(test,ir.fresh());
        for (String k:l.initial().keySet()) {
            String init=k.equals(w.value())?(minimum?"2147483647":"-2147483648"):l.start();
            miss.lines.add(carried(local.get(k),init,begin,renameValues(l.next().get(k),local),body));
        }
        miss.lines.add(renameValues(join.lines.get(join.lines.size()-2),local));
        miss.lines.add("br i1 "+local.get(test)+", label %"+body.name+", label %"+join.name);
        for (int i=0;i<body.lines.size()-1;i++)
            body.lines.set(i,renameValues(body.lines.get(i),local));
        body.lines.set(body.lines.size()-1,"br label %"+miss.name);

        List<String> code=join.lines;
        code.clear();
        String value=displaced?w.value():ir.fresh(),index=displaced?w.position():ir.fresh();
        String limit=ir.fresh();
        code.add(carried(value,previous,pre,local.get(w.value()),miss));
        code.add(carried(index,position,pre,local.get(w.position()),miss));
        code.add(carried(limit,bound,pre,local.get(w.value()),miss));
        String next=r.value;
        String endLine=exit.lines.remove(exit.lines.size()-1);
        if (r.score!=null)
            next=ir.emit(exit.lines,renameValues(r.score,Map.of(r.cell,next,l.index(),index)));
        if (!displaced) {
            String pred=w.last()?weak:w.predicate();
            String initial=l.initial().get(w.value());
            String take=ir.emit(code,"icmp "+pred+" i32 "+value+", "+initial);
            String pick="select i1 "+take+", i32 ";
            code.add(w.value()+" = "+pick+value+", i32 "+initial);
            code.add(w.position()+" = "+pick+index+", i32 "+l.initial().get(w.position()));
            if (separate) next=ir.emit(exit.lines,pick+next+", i32 "+value);
            else {
                next=ir.emit(exit.lines,pick+next+", i32 "+fail);
                limit=ir.emit(exit.lines,pick+limit+", i32 0");
            }
        }
        code.add(l.index()+" = add i32 "+after+", 0");
        code.add(test+" = icmp eq i32 0, 1");
        code.add("br label %"+exit.name);
        exit.lines.add(endLine);
        r.outer.lines.add(0,carried(previous,fail,r.start,next,exit));
        r.outer.lines.add(0,carried(position,"0",r.start,index,exit));
        r.outer.lines.add(0,carried(bound,"0",r.start,limit,exit));
        blocks.put(begin.name,begin);
        blocks.put(miss.name,miss);
        if (closure!=null) finish(blocks,l,w,r,exit,closure,value,(int)after);
        return miss;
    }
}

final class IncrementalFold {
    private static final Pattern CELL=Pattern.compile("getelementptr \\[(\\d+) x i32\\], ptr (%\\w+), i32 0, i32 (\\S+)");
    private final Optimizer ir;
    private final Loop loop;
    private final Map<String,String> defs=new LinkedHashMap<>();
    private final Set<String> bases=new LinkedHashSet<>();
    private final Map<String,String> readFrom=new LinkedHashMap<>();
    private final Set<String> needed=new LinkedHashSet<>();
    private final Map<String,Integer> coefficients=new LinkedHashMap<>();
    private int a,d,lo,hi,first,last,step,count;
    private long cap,factor;
    private String carry,seed,term;
    private final Set<String> varying=new HashSet<>();
    private boolean affine=true;

    IncrementalFold(Optimizer ir,Loop loop) { this.ir=ir; this.loop=loop; }

    private boolean privateCell(BasicBlock entry,Matcher m) {
        Integer length=constant(m.group(1));
        return length!=null && entry.lines.contains(m.group(2)+" = alloca ["+length+" x i32]");
    }

    private boolean collect(String x,BasicBlock entry) {
        if (constant(x)!=null || x.equals(loop.index()) || x.equals(carry) || needed.contains(x)) return true;
        String rhs=defs.get(x);
        if (rhs==null) return x.startsWith("%") && !varying.contains(x);
        Matcher read=READ32.matcher(x+" = "+rhs);
        if (read.matches()) {
            Matcher cell=CELL.matcher(defs.getOrDefault(read.group(2),""));
            if (!cell.matches() || !privateCell(entry,cell) || constant(cell.group(1))<=hi
                    || !cell.group(3).equals(loop.index())) return false;
            bases.add(cell.group(2));
            readFrom.put(x,cell.group(2));
            needed.add(read.group(2));
        } else {
            Matcher op=BINARY.matcher(rhs);
            if (!op.matches() || !collect(op.group(2),entry) || !collect(op.group(3),entry)) return false;
            int left=coefficients.getOrDefault(op.group(2),0),right=coefficients.getOrDefault(op.group(3),0);
            if (left!=0 || right!=0) {
                Integer k=constant(op.group(3)),v=constant(op.group(2));
                int scale;
                switch (op.group(1)) {
                    case "add" -> scale=left+right;
                    case "sub" -> scale=left-right;
                    case "mul" -> {
                        if (k!=null) scale=left*k;
                        else if (v!=null) scale=right*v;
                        else { affine=false; scale=0; }
                    }
                    case "shl" -> scale=left<<k;
                    default -> { affine=false; scale=0; }
                }
                coefficients.put(x,scale);
            }
        }
        needed.add(x);
        return true;
    }

    private boolean recognize(BasicBlock entry) {
        for (String line:loop.instructions()) {
            int at=line.indexOf(" = ");
            if (at<=0 || line.contains("undef") || line.contains("poison")) return false;
            String rhs=line.substring(at+3);
            if (!READ32.matcher(line).matches() && !CELL.matcher(rhs).matches()) {
                Matcher op=BINARY.matcher(rhs);
                if (!op.matches()) return false;
                Integer k=constant(op.group(3));
                switch (op.group(1)) {
                    case "add","sub","mul" -> {}
                    case "shl" -> { if (k==null || k<0 || k>=32) return false; }
                    case "srem","sdiv" -> { if (k==null || k<=1) return false; }
                    default -> { return false; }
                }
            }
            defs.put(line.substring(0,at),rhs);
        }
        for (String key:loop.initial().keySet()) if (!key.equals(loop.index())) carry=key;
        seed=loop.initial().get(carry);
        if (seed==null || constant(seed)==null && !seed.startsWith("%")) return false;
        term=loop.next().get(carry);
        Matcher lastOp=BINARY.matcher(defs.getOrDefault(term,""));
        if (!lastOp.matches()) return false;
        if (lastOp.group(1).equals("srem")) {
            d=constant(lastOp.group(3));
            term=lastOp.group(2);
        }
        coefficients.put(carry,1);
        if (!collect(term,entry) || bases.isEmpty()) return false;
        a=coefficients.getOrDefault(term,0);
        if (d>0) cap=Integer.MAX_VALUE-(long)a*(d-1);
        return true;
    }

    private String op(List<String> code,String text) { return ir.emit(code,text); }
    private BasicBlock block(String kind) { return new BasicBlock("p6fold"+kind+ir.fresh().substring(1)); }

    private String evaluate(List<String> code,String i,String changed,String replacement) {
        Map<String,String> names=new LinkedHashMap<>();
        names.put(loop.index(),i);
        names.put(carry,"0");
        for (var e:defs.entrySet()) {
            String key=e.getKey();
            if (!needed.contains(key)) continue;
            if (replacement!=null && changed.equals(readFrom.get(key))) names.put(key,replacement);
            else names.put(key,op(code,renameValues(e.getValue(),names)));
        }
        return names.get(term);
    }

    private long product(long x,long y) { return d==0?(int)(x*y):x*y%d; }

    private String initialize(Map<String,BasicBlock> blocks,BasicBlock gate,BasicBlock use,String tag) {
        if (d==0) {
            gate.lines.add("br label %"+use.name);
            return tag;
        }
        BasicBlock scan=block("scan");
        blocks.put(scan.name,scan);
        String fresh=op(gate.lines,"icmp eq i64 "+tag+", -2");
        gate.lines.add("br i1 "+fresh+", label %"+scan.name+", label %"+use.name);
        List<String> c=scan.lines;
        String i=ir.fresh(),h=ir.fresh();
        String t=evaluate(c,i,null,null);
        String ok=op(c,"icmp ule i32 "+t+", "+cap);
        String mul=op(c,"mul i32 "+h+", "+a);
        String sum=op(c,"add i32 "+mul+", "+t);
        String value=op(c,"srem i32 "+sum+", "+d);
        String next=op(c,"add i32 "+i+", "+step);
        String more=op(c,"icmp ne i32 "+i+", "+last);
        String repeat=op(c,"and i1 "+more+", "+ok);
        String wide=op(c,"zext i32 "+value+" to i64");
        String initial=op(c,"select i1 "+ok+", i64 "+wide+", i64 -1");
        c.add(0,i+" = phi i32 [ "+first+", %"+gate.name+" ], [ "+next+", %"+scan.name+" ]");
        c.add(0,h+" = phi i32 [ 0, %"+gate.name+" ], [ "+value+", %"+scan.name+" ]");
        c.add("br i1 "+repeat+", label %"+scan.name+", label %"+use.name);
        return op(use.lines,"phi i64 [ "+tag+", %"+gate.name+" ], [ "+initial+", %"+scan.name+" ]");
    }

    private String apply(List<String> c,String bias) {
        if (d==0) {
            String low=op(c,"trunc i64 "+bias+" to i32");
            String m=op(c,"mul i32 "+seed+", "+factor);
            return op(c,"add i32 "+m+", "+low);
        }
        String input=op(c,"zext i32 "+seed+" to i64");
        String m=op(c,"mul i64 "+input+", "+factor);
        String sum=op(c,"add i64 "+bias+", "+m);
        String r=op(c,"urem i64 "+sum+", "+d);
        return op(c,"trunc i64 "+r+" to i32");
    }

    private String update(List<String> c,String bias,String base,String stored,String pos) {
        String prev=evaluate(c,pos,null,null);
        String now=evaluate(c,pos,base,stored);
        String delta=op(c,"sub i32 "+now+", "+prev);
        String power=op(c,"sub i32 "+(step>0?last+", "+pos:pos+", "+last));
        if (Math.abs(step)>1) power=op(c,"udiv i32 "+power+", "+Math.abs(step));
        boolean narrow=d>0 && d<=(1<<21) && a>1;
        long inv=narrow?Long.divideUnsigned(-1L,d)+1:0;
        if (narrow) {
            String r=op(c,"srem i32 "+delta+", "+d);
            String neg=op(c,"icmp slt i32 "+r+", 0");
            String plus=op(c,"add i32 "+r+", "+d);
            String fixed=op(c,"select i1 "+neg+", i32 "+plus+", i32 "+r);
            delta=op(c,"zext i32 "+fixed+" to i64");
        } else if (d!=0) delta=op(c,"sext i32 "+delta+" to i64");
        long k=d==0?a:a%d;
        String type=d==0?"i32":"i64";
        for (long bit=1;bit<count && k!=1;bit<<=1) {
            String mask=op(c,"and i32 "+power+", "+bit);
            String set=op(c,"icmp ne i32 "+mask+", 0");
            if (narrow) {
                String weight=op(c,"select i1 "+set+", i64 "+(inv*k)+", i64 "+inv);
                String low=op(c,"mul i64 "+delta+", "+weight);
                String wide=op(c,"zext i64 "+low+" to i128");
                String prod=op(c,"mul i128 "+wide+", "+d);
                String high=op(c,"lshr i128 "+prod+", 64");
                delta=op(c,"trunc i128 "+high+" to i64");
            } else {
                String weight=op(c,"select i1 "+set+", "+type+" "+k+", "+type+" 1");
                delta=op(c,"mul "+type+" "+delta+", "+weight);
                if (d!=0) delta=op(c,"srem i64 "+delta+", "+d);
            }
            k=product(k,k);
        }
        String adjusted;
        if (d==0) {
            String low=op(c,"trunc i64 "+bias+" to i32");
            String x=op(c,"add i32 "+low+", "+delta);
            adjusted=op(c,"zext i32 "+x+" to i64");
        } else {
            String t=op(c,"add i64 "+bias+", "+delta);
            String r=op(c,"srem i64 "+t+", "+d);
            String negative=op(c,"icmp slt i64 "+r+", 0");
            String plus=op(c,"add i64 "+r+", "+d);
            String residue=op(c,"select i1 "+negative+", i64 "+plus+", i64 "+r);
            String fits=op(c,"icmp ule i32 "+now+", "+cap);
            adjusted=op(c,"select i1 "+fits+", i64 "+residue+", i64 -1");
        }
        return adjusted;
    }

    private record Edit(int line,String base,String index) {}
    private record Chain(BasicBlock tail,String bias) {}

    private boolean inspect(List<String> lines,List<Edit> edits,Map<String,String> pointers,BasicBlock entry) {
        for (int i=0;i<lines.size();i++) {
            String line=lines.get(i);
            if (line.contains("call ") || line.contains("atomic") || line.contains("alloca ")
                    || line.contains(" = phi ") || line.contains("poison") || line.contains("undef")) return false;
            if (!line.startsWith("store ")) continue;
            Matcher store=WRITE32.matcher(line);
            if (!store.matches()) return false;
            Matcher dest=CELL.matcher(pointers.getOrDefault(store.group(2),""));
            if (!dest.matches() || !privateCell(entry,dest)
                    || !(dest.group(3).startsWith("%") || constant(dest.group(3))!=null)) return false;
            if (bases.contains(dest.group(2))) edits.add(new Edit(i,dest.group(2),dest.group(3)));
        }
        return true;
    }

    private Chain track(Map<String,BasicBlock> blocks,BasicBlock start,List<String> code,
                        List<Edit> edits,Map<String,String> names,String current,boolean initialized) {
        int copied=0;
        BasicBlock b=start;
        for (Edit edit:edits) {
            b.lines.addAll(code.subList(copied,edit.line));
            String pos=renameValues(edit.index,names);
            Matcher store=WRITE32.matcher(code.get(edit.line));
            if (!store.matches()) throw new IllegalStateException("lost point store");
            BasicBlock correct=block("change"),commit=block("commit");
            String offset=op(b.lines,"sub i32 "+pos+", "+lo);
            String active=op(b.lines,"icmp ult i32 "+offset+", "+(hi-lo+1));
            if (Math.abs(step)>1) {
                String residue=op(b.lines,"urem i32 "+offset+", "+Math.abs(step));
                String member=op(b.lines,"icmp eq i32 "+residue+", 0");
                active=op(b.lines,"and i1 "+active+", "+member);
            }
            if (!initialized || d!=0) {
                String enabled=op(b.lines,"icmp sge i64 "+current+", 0");
                active=op(b.lines,"and i1 "+active+", "+enabled);
            }
            b.lines.add("br i1 "+active+", label %"+correct.name+", label %"+commit.name);
            String updated=update(correct.lines,current,edit.base,store.group(1),pos);
            correct.lines.add("br label %"+commit.name);
            current=op(commit.lines,"phi i64 [ "+current+", %"+b.name+" ], [ "+updated+", %"+correct.name+" ]");
            blocks.put(correct.name,correct);
            blocks.put(commit.name,commit);
            copied=edit.line;
            b=commit;
        }
        b.lines.addAll(code.subList(copied,code.size()-1));
        return new Chain(b,current);
    }

    boolean expand(Map<String,BasicBlock> blocks,BasicBlock exit,int stride,boolean inclusive) {
        Integer start=constant(loop.start()),end=constant(loop.limit());
        BasicBlock pre=loop.before(),head=loop.head(),body=loop.body(),entry=blocks.get("entry");
        if (loop.initial().size()!=2 || head.lines.size()!=4 || start==null || end==null || start<0
                || stride==0 || stride==Integer.MIN_VALUE || body.lines.size()>22 || entry==null
                || pre.predecessors.size()!=1
                || exit.predecessors.size()!=1 || exit.predecessors.get(0)!=head) return false;
        long distance=(stride>0?(long)end-start:(long)start-end)+(inclusive?1:0);
        if (distance<=0) return false;
        long n=(distance-1)/Math.abs(stride)+1;
        long after=start+n*stride;
        if (n<48 || n>Integer.MAX_VALUE || after>Integer.MAX_VALUE || after<Integer.MIN_VALUE) return false;
        step=stride; count=(int)n; first=start; last=(int)(after-step);
        lo=Math.min(first,last);hi=Math.max(first,last);
        if (lo<0) return false;
        BasicBlock outer=pre.predecessors.get(0);
        if (outer.predecessors.size()!=2 || !outer.predecessors.contains(exit)
                || !terminator(exit).equals("br label %"+outer.name)) return false;
        Matcher branch=COND.matcher(terminator(outer));
        if (!branch.matches() || !branch.group(2).equals(pre.name) || branch.group(3).equals(pre.name)) return false;
        BasicBlock from=outer.predecessors.get(outer.predecessors.get(0)==exit?1:0);
        if (from==outer || outer==pre || outer==head || outer==body || outer==exit || exit==pre) return false;
        for (String line:outer.lines)
            if (line.contains("call ") || line.startsWith("store ") || line.contains("atomic")) return false;
        for (BasicBlock b:List.of(outer,pre,head,body,exit)) for (String line:b.lines) {
            int at=line.indexOf(" = ");
            if (at>0) varying.add(line.substring(0,at));
        }
        if (!recognize(entry)) return false;
        List<Edit> prefix=new ArrayList<>(),suffix=new ArrayList<>();
        Map<String,String> sites=new LinkedHashMap<>();
        for (BasicBlock b:blocks.values()) for (String row:b.lines) {
            int at=row.indexOf(" = getelementptr ");
            if (at>0) sites.put(row.substring(0,at),row.substring(at+3));
        }
        if (!inspect(pre.lines,prefix,sites,entry) || !inspect(exit.lines,suffix,sites,entry)
                || prefix.size()+suffix.size()>4) return false;
        boolean identical=prefix.isEmpty() && suffix.isEmpty() && !varying.contains(seed);
        if (!identical && (!affine || a<=0 || cap<0)) return false;
        if (identical) d=0;
        factor=identical?0:1;
        long k=d==0?a:a%d;
        for (int j=count;j!=0;j>>>=1) {
            if ((j&1)!=0) factor=product(factor,k);
            k=product(k,k);
        }
        String value=ir.fresh(),tag=ir.fresh();
        Map<String,String> values=Map.of(carry,value,loop.index(),Long.toString(after),loop.condition(),"false");
        for (BasicBlock b:blocks.values()) if (b!=head && b!=body)
            b.lines.replaceAll(s->renameValues(s,values));
        BasicBlock gate=block("gate"),use=block("test"),fast=block("apply");
        for (BasicBlock b:List.of(gate,use,fast)) blocks.put(b.name,b);
        outer.lines.set(outer.lines.size()-1,renameValues(terminator(outer),Map.of("%"+pre.name,"%"+gate.name)));
        Chain prepared=track(blocks,gate,pre.lines,prefix,values,tag,false);
        pre.lines=new ArrayList<>(List.of(terminator(pre)));
        String basis=initialize(blocks,prepared.tail,use,prepared.bias);
        String valid=op(use.lines,"icmp sge i64 "+basis+", 0");
        if (d!=0) {
            String small=op(use.lines,"icmp ult i32 "+seed+", "+d);
            valid=op(use.lines,"and i1 "+valid+", "+small);
        }
        use.lines.add("br i1 "+valid+", label %"+fast.name+", label %"+pre.name);
        String answer=apply(fast.lines,basis);
        fast.lines.add("br label %"+exit.name);

        List<String> extra=new ArrayList<>();
        String current=basis;
        if (d==0) {
            String startTerm=op(extra,"mul i32 "+seed+", "+factor);
            String diff=op(extra,"sub i32 "+value+", "+startTerm);
            current=op(extra,"zext i32 "+diff+" to i64");
        }
        List<String> code=exit.lines;
        exit.lines=extra;
        Chain revised=track(blocks,exit,code,suffix,values,current,true);
        revised.tail.lines.add(code.get(code.size()-1));
        current=revised.bias;
        String latch=revised.tail.name;
        if (exit!=revised.tail)
            outer.lines.replaceAll(row->row.contains(" = phi ")?
                    row.replace(", %"+exit.name+" ]",", %"+latch+" ]"):row);
        exit.lines.add(0,value+" = phi i32 [ "+carry+", %"+head.name+" ], [ "+answer+", %"+fast.name+" ]");
        outer.lines.add(0,tag+" = phi i64 [ -2, %"+from.name+" ], [ "+current+", %"+latch+" ]");
        return true;
    }
}
