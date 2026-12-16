package impl;

import java.util.*;
import java.util.regex.*;
import static impl.IR.*;

// Keep the entry guard so a zero-trip loop cannot acquire a load or store.
final class LoopRotation {
    private final Optimizer ir;
    LoopRotation(Optimizer ir) { this.ir = ir; }

    private record OrderedUpdate(String predicate,String active,String op) {}
    private List<String> unitDistance(Map<String,OrderedUpdate> changes,Map<String,String> initial,String a,String b) {
        Map<String,Integer> step=new LinkedHashMap<>();
        for (String key:List.of(a,b)) {
            OrderedUpdate u=changes.get(key);
            Integer k=constant(u.active);
            if (k==null || u.op==null) return null;
            step.put(key,u.op.equals("add")?k:-k);
        }
        int da=step.get(a), db=step.get(b);
        if (changes.get(a).predicate.equals(changes.get(b).predicate) ||
                da!=(changes.get(a).predicate.equals("slt")?1:-1) || da!=db) return null;
        String x=initial.get(a), y=initial.get(b);
        List<String> code=new ArrayList<>();
        String less=ir.emit(code,"icmp slt i32 "+x+", "+y);
        for (var item:changes.entrySet()) {
            String k=item.getKey(), start=initial.get(k);
            boolean low=item.getValue().predicate.equals("slt");
            String value;
            if (k.equals(a) || k.equals(b)) value=k.equals(a)?y:x;
            else {
                String distance=ir.emit(code,"sub i32 "+(low?y:x)+", "+(low?x:y));
                OrderedUpdate u=item.getValue();
                String increment=initial.getOrDefault(u.active,u.active);
                String delta=ir.emit(code,"mul i32 "+distance+", "+increment);
                value=ir.emit(code,u.op+" i32 "+start+", "+delta);
            }
            code.add(k+" = select i1 "+less+", i32 "+(low?value:start)+", i32 "+(low?start:value));
        }
        return code;
    }

    private boolean orderRun(Map<String,OrderedUpdate> changes, Map<String,String> defs,
                             String a,String b) {
        if (changes.get(a).predicate.equals(changes.get(b).predicate)) return false;
        for (OrderedUpdate update:changes.values()) {
            String delta=update.active;
            OrderedUpdate dep=changes.get(delta);
            if (update.op==null || defs.containsKey(delta) ||
                    (dep!=null && dep.predicate.equals(update.predicate))) return false;
        }
        return true;
    }

    private String pathLength(List<String> code,Map<String,OrderedUpdate> changes,
                              Map<String,String> names,String a,String b) {
        String x=names.get(a), y=names.get(b);
        String lt=ir.emit(code,"icmp slt i32 "+x+", "+y);
        String gap=ir.emit(code,"sub i32 "+y+", "+x);
        String neg=ir.emit(code,"sub i32 "+x+", "+y);
        String distance=ir.emit(code,"select i1 "+lt+", i32 "+gap+", i32 "+neg);
        Map<String,String> strides=new LinkedHashMap<>();
        for (String key:List.of(a,b)) {
            OrderedUpdate u=changes.get(key);
            boolean upward=key.equals(a)==u.predicate.equals("slt");
            String delta=renameValues(u.active,names);
            if (upward!=u.op.equals("add")) delta=ir.emit(code,"sub i32 0, "+delta);
            strides.put(u.predicate,delta);
        }
        String low=strides.get("slt"), high=strides.get("sgt");
        String stride=low.equals(high)?low:ir.emit(code,"select i1 "+lt+", i32 "+low+", i32 "+high);
        String safe=ir.emit(code,"icmp sgt i32 "+stride+", 0");
        String den=ir.emit(code,"select i1 "+safe+", i32 "+stride+", i32 -1");
        String prev=ir.emit(code,"sub i32 "+distance+", 1");
        String extra=ir.emit(code,"udiv i32 "+prev+", "+den);
        return ir.emit(code,"add i32 "+extra+", 1");
    }

    private boolean groupOrderedSteps(BasicBlock head,BasicBlock body,Matcher branch) {
        int count=head.lines.size()-2;
        if (count<2 || count>4 || body.lines.size()<3 || body.lines.size()>12) return false;
        String test=head.lines.get(count);
        if (!test.startsWith(branch.group(1)+" = icmp ne i32 ")) return false;
        Matcher cmp=COMPARE.matcher(test.substring(test.indexOf(" = ")+3));
        if (!cmp.matches() || cmp.group(2).equals(cmp.group(3))) return false;
        String a=cmp.group(2), b=cmp.group(3);
        Map<String,String> defs=new LinkedHashMap<>();
        for (String line:body.lines.subList(0,body.lines.size()-1)) {
            int split=line.indexOf(" = ");
            if (split<0 || !safeArithmetic(line.substring(split+3)) || line.contains("undef") || line.contains("poison")) return false;
            defs.put(line.substring(0,split),line.substring(split+3));
        }
        Map<String,OrderedUpdate> changes=new LinkedHashMap<>();
        Map<String,String> state=new LinkedHashMap<>(), initialValues=new LinkedHashMap<>();
        BasicBlock before=head.predecessors.get(head.predecessors.get(0)==body?1:0);
        List<String> code=new ArrayList<>();
        for (int i=0;i<count;i++) {
            String phi=head.lines.get(i);
            if (!phi.contains(" = phi i32 ") || phi.contains("undef")) return false;
            String key=phi.substring(0,phi.indexOf(" = ")), next=edgeValue(phi,body.name);
            String start=edgeValue(phi,before.name);
            if (next==null || start==null) return false;
            initialValues.put(key,start);
            String update=defs.getOrDefault(next,""), neutral=key, operation=null;
            Matcher op=BINARY.matcher(update);
            if (op.matches() && op.group(2).equals(key) && (op.group(1).equals("add") || op.group(1).equals("sub"))) {
                neutral="0";
                operation=op.group(1);
                update=defs.getOrDefault(op.group(3),"");
            }
            Matcher pick=CHOICE.matcher(update);
            if (!pick.matches()) return false;
            Matcher order=COMPARE.matcher(defs.getOrDefault(pick.group(1),""));
            if (!order.matches() || !order.group(1).startsWith("s")) return false;
            boolean reversed=order.group(2).equals(b) && order.group(3).equals(a);
            if (!reversed && (!order.group(2).equals(a) || !order.group(3).equals(b))) return false;
            boolean less=order.group(1).startsWith("sl")!=reversed;
            boolean invert=pick.group(2).equals(neutral);
            if (!invert && !pick.group(3).equals(neutral)) return false;
            changes.put(key,new OrderedUpdate(less!=invert?"slt":"sgt",pick.group(invert?3:2),operation));
            String fresh=ir.fresh();
            state.put(key,fresh);
            String back="[ "+next+", %"+body.name+" ]";
            code.add(fresh+phi.substring(phi.indexOf(" = ")).replace(back,"[ "+key+", %"+head.name+" ]"));
        }
        if (!state.containsKey(a) || !state.containsKey(b)) return false;
        boolean repeat=orderRun(changes,defs,a,b);
        List<String> direct=repeat?unitDistance(changes,initialValues,a,b):null;
        if (direct!=null) {
            direct.add(test);
            direct.add("br label %"+branch.group(3));
            head.lines=direct;
            return true;
        }
        boolean dependent=changes.containsKey(changes.get(a).active) || changes.containsKey(changes.get(b).active);
        int width=!repeat?4:dependent?8:2;
        for (int step=0;step<width;step++) {
            Map<String,String> names=new LinkedHashMap<>(state);
            String scale=repeat && step==0?pathLength(code,changes,names,a,b):null;
            names.put(branch.group(1),"true");
            for (var def:defs.entrySet()) names.put(def.getKey(),ir.emit(code,renameValues(def.getValue(),names)));
            for (var entry:changes.entrySet()) {
                OrderedUpdate u=entry.getValue();
                String key=entry.getKey(), initial=names.get(key);
                String cond=ir.emit(code,"icmp "+u.predicate+" i32 "+names.get(a)+", "+names.get(b));
                String active=renameValues(u.active,names);
                if (scale!=null) active=ir.emit(code,"mul i32 "+active+", "+scale);
                if (u.op!=null) active=ir.emit(code,u.op+" i32 "+initial+", "+active);
                String value=ir.emit(code,"select i1 "+cond+", i32 "+active+", i32 "+initial);
                state.put(key,value);
            }
        }
        state.forEach((k,v)->code.add(k+" = add i32 "+v+", 0"));
        code.add(test);
        code.add("br i1 "+branch.group(1)+", label %"+head.name+", label %"+branch.group(3));
        head.lines=code;
        return true;
    }

    private void rotateIdentityStore(BasicBlock head,BasicBlock body,Matcher branch,ProvenRead witness) {
        int p=head.lines.size()-4, k=body.lines.size()-4;
        if (p<1 || p>4 || k<0 || k>16) return;
        String address=head.lines.get(p), other=body.lines.get(k);
        if (!address.contains(" = getelementptr ") || !other.contains(" = getelementptr ")) return;
        String first=address.substring(0,address.indexOf(" = ")), second=other.substring(0,other.indexOf(" = "));
        Matcher a=READ32.matcher(head.lines.get(p+1)), b=READ32.matcher(body.lines.get(k+1));
        if (!a.matches() || !b.matches() || !a.group(2).equals(first) || !b.group(2).equals(second)) return;
        String middle=a.group(1), result=b.group(1);
        if (!body.lines.get(k+2).equals("store i32 "+result+", ptr "+first)) return;
        Map<String,String> updates=new LinkedHashMap<>();
        String state=null, test=head.lines.get(p+2), prefix=branch.group(1)+" = icmp ne i32 ";
        for (String phi:head.lines.subList(0,p)) {
            if (!phi.contains(" = phi i32 ")) return;
            String name=phi.substring(0,phi.indexOf(" = ")), back=edgeValue(phi,body.name);
            if (back==null || back.equals("undef")) return;
            updates.put(name,back);
            if (test.equals(prefix+name+", "+middle) || test.equals(prefix+middle+", "+name)) state=name;
        }
        if (state==null || !updates.get(state).equals(result) ||
                !renameValues(address,Map.of(first,second,state,middle)).equals(other)) return;
        Matcher use=REGISTER.matcher(address);
        while (use.find()) if (updates.containsKey(use.group()) && !use.group().equals(state)) return;
        for (String line:body.lines.subList(0,k)) {
            int at=line.indexOf(" = ");
            if (at<0 || line.contains("undef") || line.contains("poison")) return;
            if (safeArithmetic(line.substring(at+3))) continue;
            Matcher load=READ32.matcher(line);
            if (!load.matches() || !witness.permits(body,load.group(2))) return;
        }
        Map<String,String> names=new LinkedHashMap<>();
        List<String> out=new ArrayList<>();
        for (String phi:head.lines.subList(0,p)) {
            String name=phi.substring(0,phi.indexOf(" = ")), value=updates.get(name), start=ir.fresh();
            names.put(name,start);
            String rhs=phi.substring(name.length());
            if (!name.equals(state)) rhs=rhs.replace("[ "+value+", %"+body.name+" ]","[ "+name+", %"+body.name+" ]");
            out.add(start+rhs);
        }
        names.put(first,ir.fresh());
        String active=ir.fresh();
        names.put(branch.group(1),active);
        out.add(renameValues(address,names));
        out.add(renameValues(head.lines.get(p+1),names));
        if (p>1 || k>0) out.add(renameValues(test,names));
        out.add(renameValues(other,Map.of(second,first)));
        out.add(renameValues(body.lines.get(k+1),Map.of(second,first)));
        for (String line:body.lines.subList(0,k)) out.add(renameValues(line,names));
        out.add(renameValues(body.lines.get(k+2),names));
        for (var update:updates.entrySet()) {
            String name=update.getKey();
            if (!name.equals(state)) out.add(name+" = select i1 "+active+", i32 "+
                    renameValues(update.getValue(),names)+", i32 "+names.get(name));
        }
        out.add(state+" = add i32 "+result+", 0");
        out.add(prefix+middle+", "+result);
        out.add(terminator(head));
        head.lines=out;
        body.lines=new ArrayList<>(List.of(terminator(body)));
    }

    private void batchFixedPoint(BasicBlock head,BasicBlock body) {
        int n=head.lines.size();
        String phi=head.lines.get(0);
        if (n<5 || n>10 || !phi.contains(" = phi i32 ")) return;
        String state=phi.substring(0,phi.indexOf(" = ")), result=edgeValue(phi,body.name);
        if (result==null || state.equals(result)) return;
        String test=head.lines.get(n-2);
        Matcher link=COND.matcher(terminator(head));
        if (!link.matches() || !test.startsWith(link.group(1)+" = icmp ne i32 ")) return;
        Matcher cmp=COMPARE.matcher(test.substring(test.indexOf(" = ")+3));
        if (!cmp.matches() || !((state.equals(cmp.group(2)) && result.equals(cmp.group(3))) ||
                (state.equals(cmp.group(3)) && result.equals(cmp.group(2))))) return;
        List<String> transfer=head.lines.subList(1,n-2);
        boolean read=false,built=false;
        for (String s:transfer) {
            int at=s.indexOf(" = ");
            if (at<0 || s.contains("undef") || s.contains("poison")) return;
            if (READ32.matcher(s).matches()) read=true;
            else if (!safeArithmetic(s.substring(at+3))) return;
            built|=s.substring(0,at).equals(result);
        }
        if (!read || !built) return;
        String input=ir.fresh();
        List<String> code=new ArrayList<>();
        code.add(input+phi.substring(phi.indexOf(" = ")));
        for (int j=1;j<4;j++) {
            Map<String,String> names=new LinkedHashMap<>();
            names.put(state,input);
            for (String s:transfer) {
                names.put(s.substring(0,s.indexOf(" = ")),ir.fresh());
                code.add(renameValues(s,names));
            }
            input=names.get(result);
        }
        code.add(state+" = add i32 "+input+", 0");
        code.addAll(head.lines.subList(1,n));
        head.lines=code;
    }

    private void placeBody(Map<String,BasicBlock> blocks,BasicBlock head,BasicBlock body) {
        Map<String,BasicBlock> ordered=new LinkedHashMap<>();
        for (BasicBlock b:blocks.values()) {
            if (b==head) ordered.put(body.name,body);
            if (b!=body) ordered.put(b.name,b);
        }
        blocks.clear();
        blocks.putAll(ordered);
        rebuildPredecessors(blocks);
    }

    private String transferGuard(List<String> lines,String condition,String index,String next,
                                 String change,boolean leading,String value) {
        Map<String,String> m=new LinkedHashMap<>();
        m.put(index,value);
        if (leading) m.put(next,ir.emit(lines,renameValues(change,m)));
        return ir.emit(lines,renameValues(condition,m));
    }

    boolean foldGuardedStore(Map<String,BasicBlock> blocks,BasicBlock head) {
        boolean leading=head.lines.size()==4;
        if (head.predecessors.size()!=2 || (!leading && head.lines.size()!=3)) return false;
        String phi=head.lines.get(0);
        int at=phi.indexOf(" = phi i32 ");
        if (at<1) return false;
        String index=phi.substring(0,at);
        Matcher guard=COND.matcher(terminator(head));
        if (!guard.matches() || !head.lines.get(leading?2:1).startsWith(guard.group(1)+" = icmp ")) return false;
        BasicBlock test=blocks.get(guard.group(2)),exit=blocks.get(guard.group(3));
        if (test==head || exit==head || exit==test || test.predecessors.size()!=1 || test.lines.size()!=(leading?4:5)
                || exit.predecessors.size()!=2 || exit.lines.size()<3) return false;
        List<String> code=new ArrayList<>(test.lines);
        if (leading) code.add(0,head.lines.get(1));
        Matcher check=COND.matcher(terminator(test));
        if (!check.matches() || !check.group(3).equals(exit.name) || !code.get(3).startsWith(check.group(1)+" = icmp ")) return false;
        BasicBlock body=blocks.get(check.group(2));
        if (body==test || body==head || body==exit || body.predecessors.size()!=1 || body.lines.size()!=3
                || !terminator(body).equals("br label %"+head.name) || !head.predecessors.contains(body)) return false;
        String next=edgeValue(phi,body.name);
        if (next==null || !code.get(0).startsWith(next+" = ")) return false;
        Matcher op=BINARY.matcher(code.get(0).substring(next.length()+3));
        if (!op.matches() || !op.group(2).equals(index) || !(op.group(1).equals("add") || op.group(1).equals("sub"))) return false;
        String[] from=code.get(1).split(" = ",2),to=body.lines.get(0).split(" = ",2),
                finalTo=exit.lines.get(0).split(" = ",2);
        if (from.length!=2 || to.length!=2 || finalTo.length!=2 || !to[1].equals(finalTo[1])) return false;
        Matcher addr=ARRAY_GEP.matcher(from[1]), dest=ARRAY_GEP.matcher(to[1]);
        if (!addr.matches() || !dest.matches() || !addr.group(3).equals(next) || !dest.group(3).equals(index)
                || !addr.group(1).equals(dest.group(1)) || !addr.group(2).equals(dest.group(2))) return false;
        Matcher load=READ32.matcher(code.get(2)),move=WRITE32.matcher(body.lines.get(1)),
                last=WRITE32.matcher(exit.lines.get(1));
        if (!load.matches() || !move.matches() || !last.matches() || !load.group(2).equals(from[0])
                || !move.group(2).equals(to[0]) || !move.group(1).equals(load.group(1))
                || !last.group(2).equals(finalTo[0])) return false;
        BasicBlock before=head.predecessors.get(head.predecessors.get(0)==body?1:0);
        if (before==head || before==exit || !terminator(before).equals("br label %"+head.name)) return false;
        String initial=edgeValue(phi,before.name);
        if (initial==null || initial.equals("undef")) return false;
        for (BasicBlock q:blocks.values()) if (q!=head) for (String line:q.lines) {
            Matcher reg=REGISTER.matcher(line);
            while (reg.find()) {
                if (reg.group().equals(guard.group(1))) return false;
                if (leading && q!=test && q!=body && reg.group().equals(next)) return false;
            }
        }
        String predicate=head.lines.get(leading?2:1).split(" = ",2)[1];
        int n=before.lines.size();
        if (n<3) return false;
        Matcher read=READ32.matcher(before.lines.get(n-2));
        if (!read.matches() || !last.group(1).equals(read.group(1)) ||
                !before.lines.get(n-3).equals(read.group(2)+" = "+renameValues(to[1],Map.of(index,initial)))) return false;
        String compare=code.get(3).substring(check.group(1).length()+3);
        String change=code.get(0).substring(next.length()+3);
        String cursor=ir.fresh();
        BasicBlock end=new BasicBlock("p6restore"+ir.nextOptimized++);
        before.lines.remove(n-1);
        String initOK=transferGuard(before.lines,predicate,index,next,change,leading,initial);
        BasicBlock first=new BasicBlock("p6initial"+ir.nextOptimized++);
        BasicBlock begin=new BasicBlock("p6commit"+ir.nextOptimized++);
        before.lines.add("br i1 "+initOK+", label %"+first.name+", label %"+exit.name);
        Map<String,String> clone=new LinkedHashMap<>();
        clone.put(index,initial);
        for (String line:code.subList(0,4)) {
            clone.put(line.split(" = ",2)[0],ir.fresh());
            first.lines.add(renameValues(line,clone));
        }
        first.lines.add("br i1 "+clone.get(check.group(1))+", label %"+begin.name+", label %"+exit.name);
        begin.lines.add("store i32 "+clone.get(load.group(1))+", ptr "+read.group(2));
        String start=clone.get(next);
        begin.lines.add("br label %"+head.name);
        head.lines.clear();
        head.lines.add(cursor+" = phi i32 [ "+start+", %"+begin.name+" ], [ "+next+", %"+test.name+" ]");
        String valid=transferGuard(head.lines,predicate,index,next,change,leading,cursor);
        head.lines.add("br i1 "+valid+", label %"+test.name+", label %"+end.name);
        code.remove(code.size()-1);
        code.addAll(body.lines.subList(0,2));
        code.replaceAll(x->renameValues(x,Map.of(index,cursor)));
        code.add("br i1 "+check.group(1)+", label %"+head.name+", label %"+end.name);
        String position=cursor;
        test.lines=code;
        String ptr=ir.emit(end.lines,renameValues(to[1],Map.of(index,position)));
        end.lines.add("store i32 "+last.group(1)+", ptr "+ptr);
        end.lines.add("br label %"+exit.name);
        exit.lines.remove(1);
        exit.lines.add(0,index+" = phi i32 [ "+initial+", %"+before.name+" ], [ "+initial+", %"+first.name+" ], [ "+position+", %"+end.name+" ]");
        blocks.remove(body.name);
        for (BasicBlock q:List.of(first,begin,end)) blocks.put(q.name,q);

        return true;
    }

    void rotateLoops(Map<String,BasicBlock> blocks) {
        rebuildPredecessors(blocks);
        ProvenRead witness=new ProvenRead(blocks);
        for (BasicBlock head:new ArrayList<>(blocks.values())) {
            if (!blocks.containsKey(head.name) || head.predecessors.size()!=2) continue;
            Matcher branch=COND.matcher(terminator(head));
            if (!branch.matches()) continue;
            BasicBlock body=blocks.get(branch.group(2));
            if (body==head || body.predecessors.size()!=1 || !terminator(body).equals("br label %"+head.name)
                    || !head.predecessors.contains(body) || body.lines.get(0).contains(" = phi ")) continue;
            if (branch.group(2).equals(branch.group(3))) continue;
            if (groupOrderedSteps(head,body,branch)) {
                blocks.remove(body.name);
                rebuildPredecessors(blocks);
                continue;
            }
            if (body.lines.size()>=2 && body.lines.size()<=5
                    && head.lines.stream().anyMatch(s->READ32.matcher(s).matches())
                    && ir.branches.speculatable(body)) {
                head.lines.addAll(head.lines.size()-1,body.lines.subList(0,body.lines.size()-1));
                head.lines.replaceAll(s->s.replace(", %"+body.name+" ]",", %"+head.name+" ]"));
                head.lines.set(head.lines.size()-1,"br i1 "+branch.group(1)+", label %"+head.name+", label %"+branch.group(3));
                blocks.remove(body.name);
                rebuildPredecessors(blocks);
                continue;
            }
            rotateIdentityStore(head,body,branch,witness);
            if (body.lines.size()==1) {
                batchFixedPoint(head,body);
                head.lines.replaceAll(s->s.replace(", %"+body.name+" ]",", %"+head.name+" ]"));
                head.lines.set(head.lines.size()-1,"br i1 "+branch.group(1)+", label %"+head.name+", label %"+branch.group(3));
                blocks.remove(body.name);
                rebuildPredecessors(blocks);
                continue;
            }
            BasicBlock before=head.predecessors.get(head.predecessors.get(0)==body?1:0);
            if (before==head || !terminator(before).equals("br label %"+head.name)) continue;
            Map<String,String> init=new LinkedHashMap<>(), next=new LinkedHashMap<>(), types=new LinkedHashMap<>();
            Set<String> temps=new HashSet<>();
            List<String> test=new ArrayList<>();
            boolean safe=true;
            for (String line:head.lines.subList(0,head.lines.size()-1)) {
                int eq=line.indexOf(" = ");
                if (eq<0) {safe=false;break;}
                String name=line.substring(0,eq), rhs=line.substring(eq+3);
                if (rhs.startsWith("phi ")) {
                    String a=edgeValue(line,before.name), b=edgeValue(line,body.name);
                    if (a==null || b==null) {safe=false;break;}
                    types.put(name,rhs.substring(4,rhs.indexOf(" [ ")));
                    init.put(name,a);
                    next.put(name,b);
                } else {
                    if (!reusable(rhs)) {safe=false;break;}
                    temps.add(name);
                    test.add(line);
                }
            }
            if (!safe || test.size()>10 || !temps.contains(branch.group(1))) continue;
            if (body.lines.size()<5 || next.values().stream().anyMatch(types::containsKey)) continue;
            Matcher cmp=COMPARE.matcher(test.get(test.size()-1).split(" = ",2)[1]);
            if (cmp.matches() && types.containsKey(cmp.group(2)) && types.containsKey(cmp.group(3))) continue;
            for (BasicBlock b:blocks.values()) for (String line:b.lines) {
                if (b==head && !line.contains(" = phi ")) continue;
                Matcher m=REGISTER.matcher(line);
                while (m.find()) if (temps.contains(m.group())) safe=false;
            }
            if (!safe) continue;
            Map<String,String> live=new LinkedHashMap<>(), carried=new LinkedHashMap<>();
            for (String name:types.keySet()) live.put(name,ir.fresh());
            List<String> header=new ArrayList<>(), exit=new ArrayList<>();
            for (String name:types.keySet()) {
                String end=renameValues(next.get(name),live);
                carried.put(name,end);
                String phi=" = phi "+types.get(name)+" [ "+init.get(name)+", %"+before.name+" ], [ "
                        +end+", %"+body.name+" ]";
                header.add(live.get(name)+phi);
                exit.add(name+phi);
            }
            for (String line:body.lines.subList(0,body.lines.size()-1)) header.add(renameValues(line,live));
            before.lines.remove(before.lines.size()-1);
            for (String t:temps) init.put(t,ir.fresh());
            for (String line:test) {
                before.lines.add(renameValues(line,init));
                header.add(renameValues(line,carried));
            }
            String targets=", label %"+body.name+", label %"+head.name;
            before.lines.add("br i1 "+init.get(branch.group(1))+targets);
            header.add("br i1 "+branch.group(1)+targets);
            exit.add("br label %"+branch.group(3));
            body.lines=header;
            head.lines=exit;
            placeBody(blocks,head,body);
        }
    }

}

final class GuardedScan {
    private static final Pattern ARRAY=Pattern.compile("(%\\w+) = getelementptr \\[(\\d+) x i32\\], ptr (\\S+), i32 0, i32 (\\S+)");
    private final Optimizer ir;
    private final Set<String> primitives=new LinkedHashSet<>();
    final SentinelScan sentinel;
    GuardedScan(Optimizer generator,String[] module) {
        ir=generator;
        sentinel=new SentinelScan(generator,primitives,module);
    }

    String definitions() { return String.join("",primitives); }
    private BasicBlock block() { return new BasicBlock("p6scan"+ir.fresh().substring(1)); }
    private String op(BasicBlock b,String rhs) { return ir.emit(b.lines,rhs); }

    private boolean advanceProduct(Map<String,BasicBlock> blocks,BasicBlock head) {
        if (head.predecessors.size()!=2 || head.lines.size()!=4 || !head.lines.get(0).contains(" = phi i32 ")) return false;
        String phi=head.lines.get(0), index=phi.split(" = ")[0];
        String[] product=head.lines.get(1).split(" = ",2), compare=head.lines.get(2).split(" = ",2);
        if (product.length!=2 || compare.length!=2) return false;
        Matcher mul=BINARY.matcher(product[1]), cmp=COMPARE.matcher(compare[1]), link=COND.matcher(terminator(head));
        if (!mul.matches() || !cmp.matches() || !link.matches() || !link.group(1).equals(compare[0])
                || link.group(2).equals(link.group(3)) || !mul.group(1).equals("mul")) return false;
        boolean lhs=product[0].equals(cmp.group(2));
        if (!lhs && !product[0].equals(cmp.group(3))) return false;
        String bound=cmp.group(lhs?3:2);
        if (bound.equals(index) || bound.equals(product[0]) || bound.equals("undef")
                || !cmp.group(1).startsWith(lhs?"sl":"sg")) return false;
        String pred=cmp.group(1).endsWith("e")?"sle":"slt";
        boolean left=index.equals(mul.group(2));
        if (!left && !index.equals(mul.group(3))) return false;
        String factor=mul.group(left?3:2);
        boolean square=factor.equals(index);
        Integer k=constant(factor);
        if (!square && (k==null || k<=0)) return false;
        int max=square?46340:Integer.MAX_VALUE/k;
        BasicBlock body=blocks.get(link.group(2));
        if (body==head || body.lines.size()!=2 || body.predecessors.size()!=1 || !head.predecessors.contains(body)
                || !terminator(body).equals("br label %"+head.name)) return false;
        BasicBlock before=head.predecessors.get(head.predecessors.get(0)==body?1:0);
        if (before==head || !terminator(before).equals("br label %"+head.name)) return false;
        String seed=edgeValue(phi,before.name), update=edgeValue(phi,body.name);
        if (seed==null || seed.equals("undef") || update==null || !body.lines.get(0).startsWith(update+" = ")) return false;
        Matcher inc=BINARY.matcher(body.lines.get(0).substring(update.length()+3));
        if (!inc.matches() || !inc.group(1).equals("add") || !inc.group(2).equals(index)) return false;
        Integer step=constant(inc.group(3));
        if (step==null || step<=0 || step>128 || max<31*step) return false;
        BasicBlock group=block();
        String next=ir.fresh();
        String iv=op(group,"phi i32 [ "+seed+", %"+before.name+" ], [ "+next+", %"+group.name+" ]");
        String guarded=op(group,"icmp ule i32 "+iv+", "+Math.min(max-31*step,Integer.MAX_VALUE-32*step));
        String last=op(group,"add i32 "+iv+", "+(31*step));
        String value=op(group,"mul i32 "+last+", "+(square?last:factor));
        String pass=op(group,"icmp "+pred+" i32 "+value+", "+bound);
        String ok=op(group,"and i1 "+guarded+", "+pass);
        group.lines.add(next+" = add i32 "+iv+", "+(32*step));
        group.lines.add("br i1 "+ok+", label %"+group.name+", label %"+head.name);
        before.lines.set(before.lines.size()-1,"br label %"+group.name);
        head.lines.set(0,phi.replace("[ "+seed+", %"+before.name+" ]","[ "+iv+", %"+group.name+" ]"));
        blocks.put(group.name,group);
        return true;
    }

    private boolean fixed(Map<String,BasicBlock> blocks,BasicBlock head,BasicBlock test,
                          BasicBlock body,String end,String index,String first,String rule,String last,
                          String address,String other,int length,String predicate,boolean left,String bound) {
        Integer start=constant(first), limit=constant(last);
        if (start==null || limit==null || blocks.get(end).lines.get(0).contains(" = phi ")) return false;
        boolean reverse=rule.startsWith("sg");
        long count=(reverse?(long)start-limit:(long)limit-start)+(rule.endsWith("e")?1:0);
        long base=reverse?start-count+1:start;
        if (count<8 || count>64 || base<0 || base+count>length) return false;
        int bits=count<=32?32:64;
        String ty="i"+bits;
        String guard=head.lines.get(1),success=null;
        head.lines=new ArrayList<>();
        Map<Integer,String> splats=new HashMap<>();
        for (int pos=0;pos<count;) {
            int w=Math.min(16,Math.max(4,Integer.highestOneBit((int)count-pos)));
            int offset=Math.min(pos,(int)count-w);
            String vec="<"+w+" x i32>";
            String p=op(head,address+(base+offset));
            String a=op(head,"load "+vec+", ptr "+p+", align 4");
            a=op(head,"freeze "+vec+" "+a);
            String b=splats.get(w);
            if (other!=null) {
                String q=op(head,other+(base+offset));
                b=op(head,"load "+vec+", ptr "+q+", align 4");
                b=op(head,"freeze "+vec+" "+b);
            } else if (b==null) {
                String seed=op(head,"insertelement "+vec+" poison, i32 "+bound+", i32 0");
                b=op(head,"shufflevector "+vec+" "+seed+", "+vec+" poison, "+vec+" zeroinitializer");
                splats.put(w,b);
            }
            String match=op(head,"icmp "+predicate+" "+vec+" "+(left?a:b)+", "+(left?b:a));
            String mask=op(head,"bitcast <"+w+" x i1> "+match+" to i"+w);
            String word=op(head,"zext i"+w+" "+mask+" to "+ty);
            int shift=offset+(reverse?bits-(int)count:0);
            if (shift>0) word=op(head,"shl "+ty+" "+word+", "+shift);
            success=success==null?word:op(head,"or "+ty+" "+success+", "+word);
            pos+=w;
        }
        String misses=op(head,"xor "+ty+" "+success+", -1");
        String f="@llvm."+(reverse?"ctlz":"cttz")+"."+ty;
        primitives.add("declare "+ty+" "+f+"("+ty+", i1 immarg)\n");
        String n=op(head,"call "+ty+" "+f+"("+ty+" "+misses+", i1 false)");
        if (bits>32) n=op(head,"trunc "+ty+" "+n+" to i32");
        head.lines.add(index+" = "+(reverse?"sub":"add")+" i32 "+first+", "+n);
        head.lines.add(guard);
        head.lines.add("br label %"+end);
        blocks.remove(test.name);
        blocks.remove(body.name);
        return true;
    }

    boolean run(Map<String,BasicBlock> blocks,BasicBlock head) {
        if (advanceProduct(blocks,head)) return true;
        if (head.predecessors.size()!=2 || head.lines.size()!=3 || !head.lines.get(0).contains(" = phi i32 ")) return false;
        Matcher link=COND.matcher(terminator(head));
        if (!link.matches() || !head.lines.get(1).startsWith(link.group(1)+" = ")) return false;
        String phi=head.lines.get(0), index=phi.split(" = ")[0];
        Matcher range=COMPARE.matcher(head.lines.get(1).split(" = ")[1]);
        if (!range.matches() || !range.group(2).equals(index) || range.group(3).equals(index)) return false;
        String pred=range.group(1);
        if (!pred.startsWith("s")) return false;
        boolean reverse=pred.startsWith("sg");
        int step=reverse?-1:1;

        BasicBlock test=blocks.get(link.group(2));
        boolean pair=test.lines.size()==6;
        if (test==head || test.predecessors.size()!=1 || (!pair && test.lines.size()!=4)) return false;
        Matcher cond=COND.matcher(terminator(test)), addr=ARRAY.matcher(test.lines.get(0)), load=READ32.matcher(test.lines.get(1));
        if (!cond.matches() || !cond.group(3).equals(link.group(3)) || !addr.matches() || !load.matches()
                || !addr.group(4).equals(index) || !addr.group(1).equals(load.group(2))) return false;
        String base=addr.group(3);
        String allocation=base+" = alloca ["+addr.group(2)+" x i32]";
        if (!base.startsWith("@global.") && !blocks.get("entry").lines.contains(allocation)) return false;
        Integer length=constant(addr.group(2));
        String compare=test.lines.get(test.lines.size()-2);
        if (length==null || length<8 || !compare.startsWith(cond.group(1)+" = ")) return false;
        Matcher cmp=COMPARE.matcher(compare.split(" = ")[1]);
        if (!cmp.matches()) return false;
        boolean left=cmp.group(2).equals(load.group(1));
        if (!left && !cmp.group(3).equals(load.group(1))) return false;
        String bound=cmp.group(left?3:2);
        if (bound.equals(index) || bound.equals(load.group(1)) || bound.equals("undef")) return false;
        String other=null;
        if (pair) {
            Matcher second=ARRAY.matcher(test.lines.get(2)), read=READ32.matcher(test.lines.get(3));
            if (!second.matches() || !read.matches() || !index.equals(second.group(4))
                    || !read.group(1).equals(bound) || !read.group(2).equals(second.group(1))) return false;
            String ptr=second.group(3);
            String shape="["+second.group(2)+" x i32]";
            if (!ptr.startsWith("@global.") && !blocks.get("entry").lines.contains(ptr+" = alloca "+shape)) return false;
            Integer capacity=constant(second.group(2));
            if (capacity==null || capacity<8) return false;
            length=Math.min(length,capacity);
            other="getelementptr "+shape+", ptr "+ptr+", i32 0, i32 ";
        }

        BasicBlock body=blocks.get(cond.group(2));
        if (!head.predecessors.contains(body) || body.predecessors.size()!=1 || body.lines.size()>7
                || !terminator(body).equals("br label %"+head.name)) return false;
        BasicBlock before=head.predecessors.get(head.predecessors.get(0)==body?1:0);
        if (before==head || !terminator(before).equals("br label %"+head.name)) return false;
        String first=edgeValue(phi,before.name), next=edgeValue(phi,body.name);
        if (first==null || next==null) return false;
        Map<String,Long> offsets=new HashMap<>();
        offsets.put(index,0L);
        String dest=null;
        Long distance=null;
        boolean store=false;
        for (String s:body.lines.subList(0,body.lines.size()-1)) {
            Matcher target=ARRAY.matcher(s), write=WRITE32.matcher(s);
            if (target.matches()) {
                if (dest!=null || !target.group(2).equals(addr.group(2)) || !target.group(3).equals(base)) return false;
                dest=target.group(1);
                distance=offsets.get(target.group(4));
                if (distance==null || distance*step>0) return false;
            } else if (write.matches()) {
                if (store || !write.group(2).equals(dest) || !write.group(1).equals(load.group(1))) return false;
                store=true;
            } else {
                int eq=s.indexOf(" = ");
                if (eq<0) return false;
                Matcher m=BINARY.matcher(s.substring(eq+3));
                if (!m.matches() || !m.group(2).equals(index)) return false;
                Integer n=constant(m.group(3));
                if (n==null || !(m.group(1).equals("add") || m.group(1).equals("sub"))) return false;
                offsets.put(s.substring(0,eq),m.group(1).equals("add")?n.longValue():-n.longValue());
            }
        }
        if (offsets.getOrDefault(next,0L)!=step) return false;
        if (!store && fixed(blocks,head,test,body,link.group(3),index,first,pred,range.group(3),
                "getelementptr ["+addr.group(2)+" x i32], ptr "+base+", i32 0, i32 ",
                other,length,cmp.group(1),left,bound)) return true;
        if (length<16) return false;
        if (store && (pair || length<128)) return false;
        int width=!store && length>=2048?32:16;
        String vector="<"+width+" x i32>", mask="<"+width+" x i1>";
        long delta=store?distance:0;
        long lo=reverse?width-1:-delta, hi=reverse?length-1-delta:length-width;
        Integer limit=constant(range.group(3));
        if (limit!=null) {
            long distanceToLast=width-(pred.endsWith("e")?1L:0L);
            if (reverse) lo=Math.max(lo,limit+distanceToLast);
            else hi=Math.min(hi,limit-distanceToLast);
        }
        if (hi<lo) return false;

        BasicBlock check=block(), probe=block(), commit=block();
        String iv=ir.fresh(), advance=ir.fresh();
        before.lines.remove(before.lines.size()-1);
        String operand=null;
        if (!pair) {
            String seed=op(before,"insertelement "+vector+" poison, i32 "+bound+", i32 0");
            operand=op(before,"shufflevector "+vector+" "+seed+", "+vector+" poison, "+vector+" zeroinitializer");
        }
        before.lines.add("br label %"+check.name);
        BasicBlock latch=store?commit:probe;
        check.lines.add(iv+" = phi i32 [ "+first+", %"+before.name+" ], [ "+advance+", %"+latch.name+" ]");
        String biased=op(check,"sub i32 "+iv+", "+lo);
        String inArray=op(check,"icmp ule i32 "+biased+", "+(hi-lo));
        String last=op(check,"add i32 "+iv+", "+(step*(width-1)));
        String both=inArray;
        if (limit==null) {
            String valid=op(check,"icmp "+pred+" i32 "+last+", "+range.group(3));
            both=op(check,"and i1 "+inArray+", "+valid);
        }
        check.lines.add("br i1 "+both+", label %"+probe.name+", label %"+head.name);
        String ptr=op(probe,"getelementptr ["+addr.group(2)+" x i32], ptr "+base+", i32 0, i32 "+(reverse?last:iv));
        String data=op(probe,"load "+vector+", ptr "+ptr+", align 4");
        String frozen=op(probe,"freeze "+vector+" "+data);
        if (pair) {
            String target=op(probe,other+(reverse?last:iv));
            String second=op(probe,"load "+vector+", ptr "+target+", align 4");
            operand=op(probe,"freeze "+vector+" "+second);
        }
        String matches=op(probe,"icmp "+cmp.group(1)+" "+vector+" "+(left?frozen:operand)+", "+(left?operand:frozen));
        String bits=op(probe,"bitcast "+mask+" "+matches+" to i"+width);
        String ok=op(probe,"icmp eq i"+width+" "+bits+", -1");
        String resume=iv, failed=probe.name;
        if (store) {
            probe.lines.add("br i1 "+ok+", label %"+commit.name+", label %"+head.name);
            String p=op(commit,"getelementptr i32, ptr "+ptr+", i64 "+delta);
            commit.lines.add("store "+vector+" "+frozen+", ptr "+p+", align 4");
            commit.lines.add(advance+" = add i32 "+iv+", "+(step*width));
            commit.lines.add("br label %"+check.name);
        } else {
            probe.lines.add(advance+" = add i32 "+iv+", "+(step*width));
            probe.lines.add("br i1 "+ok+", label %"+check.name+", label %"+commit.name);
            String f="@llvm."+(reverse?"ctlz":"cttz")+".i"+width;
            primitives.add("declare i"+width+" "+f+"(i"+width+", i1 immarg)\n");
            String misses=op(commit,"xor i"+width+" "+bits+", -1");
            String skip=op(commit,"call i"+width+" "+f+"(i"+width+" "+misses+", i1 true)");
            if (width<32) skip=op(commit,"zext i"+width+" "+skip+" to i32");
            resume=op(commit,(reverse?"sub":"add")+" i32 "+iv+", "+skip);
            failed=commit.name;
            commit.lines.add("br label %"+head.name);
        }
        head.lines.set(0,index+" = phi i32 [ "+iv+", %"+check.name+" ], [ "+resume+", %"+failed+" ], [ "+next+", %"+body.name+" ]");
        for (BasicBlock b:List.of(check,probe,commit)) blocks.put(b.name,b);
        return true;
    }
}

final class SentinelScan {
    private static final Pattern NAME=Pattern.compile("@(\\w+)\\(");
    private static final Pattern ARRAY=Pattern.compile("(%\\w+) = getelementptr \\[(\\d+) x i32\\], ptr (\\S+), i32 0, i32 (\\S+)");
    private static final Pattern OBJECT=Pattern.compile("([@%]\\S+) = (?:global|alloca) \\[(\\d+) x i32\\](?: zeroinitializer)?");
    private static final Pattern CALL=Pattern.compile("%\\w+ = call \\S+ @(\\w+)\\((.*)\\)");
    private final Optimizer ir;
    private final Set<String> primitives;
    private final Map<String,Integer> storage=new HashMap<>();
    private final Map<String,Map<String,Integer>> capacities=new HashMap<>();
    private String current;

    private static String name(String header) {
        Matcher m=NAME.matcher(header);
        return m.find()?m.group(1):"";
    }

    SentinelScan(Optimizer generator,Set<String> declarations,String[] module) {
        ir=generator;
        primitives=declarations;
        String caller="";
        for (String line:module) {
            String s=line.trim();
            if (s.startsWith("define ")) caller=name(s);
            Matcher obj=OBJECT.matcher(s);
            if (obj.matches()) {
                Integer n=constant(obj.group(2));
                if (n!=null) storage.put(obj.group(1),n);
            }
            if (!s.contains("ptr ") || !s.contains(" = call ")) continue;
            Matcher c=CALL.matcher(s);
            if (!c.matches()) continue;
            String callee=c.group(1);
            String[] actuals=c.group(2).split(", ");
            for (int j=0;j<actuals.length;j++) {
                if (!actuals[j].startsWith("ptr ")) continue;
                String pointer=actuals[j].substring(4), slot="%arg"+j;
                if (caller.equals(callee) && pointer.equals(slot)) continue;
                capacities.computeIfAbsent(callee,k->new HashMap<>()).merge(slot,storage.getOrDefault(pointer,0),Math::min);
            }
        }
    }

    void enter(String header) { current=name(header); }

    int capacity(String base) {
        return base.startsWith("%arg")?capacities.getOrDefault(current,Map.of()).getOrDefault(base,0)
                :storage.getOrDefault(base,0);
    }

    private BasicBlock block() { return new BasicBlock("p6find"+ir.fresh().substring(1)); }
    private String op(BasicBlock b,String rhs) { return ir.emit(b.lines,rhs); }
    private static String edge(String value,BasicBlock from) { return "[ "+value+", %"+from.name+" ]"; }
    private static void branch(BasicBlock b,String flag,BasicBlock yes,BasicBlock no) {
        b.lines.add("br i1 "+flag+", label %"+yes.name+", label %"+no.name);
    }

    boolean run(Map<String,BasicBlock> blocks,BasicBlock head,CompactStorage compact,Map<String,Span> bounds) {
        if (head.predecessors.size()!=2 || head.lines.size()!=5 || !head.lines.get(0).contains(" = phi i32 ")) return false;
        String phi=head.lines.get(0), index=phi.split(" = ")[0];
        Matcher addr=ARRAY.matcher(head.lines.get(1)), load=READ32.matcher(head.lines.get(2)), branch=COND.matcher(terminator(head));
        if (!addr.matches() || !load.matches() || !branch.matches()
                || !index.equals(addr.group(4)) || !addr.group(1).equals(load.group(2))
                || !head.lines.get(3).startsWith(branch.group(1)+" = ")) return false;
        Matcher cmp=COMPARE.matcher(head.lines.get(3).split(" = ")[1]);
        if (!cmp.matches()) return false;
        boolean left=load.group(1).equals(cmp.group(2));
        if (!left && !load.group(1).equals(cmp.group(3))) return false;
        String bound=cmp.group(left?3:2), pred=cmp.group(1);
        if (bound.equals(index) || bound.equals(load.group(1)) || bound.equals("undef")) return false;
        String base=addr.group(3);
        int length=capacity(base);
        if (length<32) return false;
        BasicBlock body=blocks.get(branch.group(2)), exit=blocks.get(branch.group(3));
        if (body==exit || body==head || exit==head || body.lines.size()!=2 || body.predecessors.size()!=1
                || !head.predecessors.contains(body) || !terminator(body).equals("br label %"+head.name)) return false;
        BasicBlock before=head.predecessors.get(head.predecessors.get(0)==body?1:0);
        if (before==head || !terminator(before).equals("br label %"+head.name)) return false;
        String seed=edgeValue(phi,before.name), update=edgeValue(phi,body.name);
        if (seed==null || seed.equals("undef") || update==null || !body.lines.get(0).startsWith(update+" = ")) return false;
        Matcher inc=BINARY.matcher(body.lines.get(0).substring(update.length()+3));
        if (!inc.matches() || !inc.group(2).equals(index) || !inc.group(3).equals("1")) return false;
        String step=inc.group(1);
        if (!step.equals("add") && !step.equals("sub")) return false;
        boolean reverse=step.equals("sub");
        boolean dynamic=bound.startsWith("%");
        Span valuesSeen=Span.get(bounds,load.group(1)), keyRange=Span.get(bounds,bound);
        long spread=valuesSeen.hi()-valuesSeen.lo();
        long variation=keyRange.hi()-keyRange.lo();
        boolean ordered=pred.startsWith("s");
        boolean less=pred.startsWith("sl")==left;
        long gap=less?valuesSeen.hi()-keyRange.lo():keyRange.hi()-valuesSeen.lo();
        boolean stable=ordered && spread>0 && spread<65536 && 8*variation<spread;
        boolean extended=stable && 8*gap<=spread;
        boolean shortRun=stable && 8*(gap-variation)>=7*spread;
        boolean prefer=extended || (length>=16384 && !shortRun);
        CompactStorage.Element narrow=compact.scan(base,keyRange,prefer);
        int w=dynamic?8:(length>=2048?32:16);
        if (narrow!=null) w=narrow.type().equals("i8")?32:16;
        String vec="<"+w+" x i32>", mask="<"+w+" x i1>";
        String gep="getelementptr ["+addr.group(2)+" x i32], ptr "+base+", i32 0, i32 ";
        BasicBlock check=block(), batch=block(), found=block(), fallback=block();
        List<String> inputs=new ArrayList<>(), values=new ArrayList<>();
        before.lines.remove(before.lines.size()-1);
        String type="i32", lanes=vec, limit=bound, relation=pred;
        if (narrow!=null) {
            type=narrow.type();
            lanes="<"+w+" x "+type+">";
            if (dynamic) limit=op(before,"trunc i32 "+bound+" to "+type);
            if (!narrow.signed() && pred.startsWith("s")) relation="u"+pred.substring(1);
        }
        BasicBlock splat=narrow==null?batch:before;
        String b=op(splat,"insertelement "+lanes+" poison, "+type+" "+limit+", i32 0");
        b=op(splat,"shufflevector "+lanes+" "+b+", "+lanes+" poison, "+vec+" zeroinitializer");
        Span arrayValues=Span.get(bounds,load.group(1)),threshold=Span.get(bounds,bound);
        long span=arrayValues.hi()-arrayValues.lo();
        boolean below=pred.equals("slt")==left;
        long accepted=below?threshold.hi()-arrayValues.lo():arrayValues.hi()-threshold.lo();
        long distance=below?-threshold.hi():threshold.lo();
        long width=threshold.hi()-threshold.lo();
        boolean likelyShort=!pred.equals("ne") && span<(1L<<31)
                && (8*accepted<span || (8*distance>span && 2*accepted<span && 4*width<span)
                  || (8*width<span && 10*distance>=span && 16*accepted<=9*span));
        if (dynamic && (pred.equals("slt") || pred.equals("sgt") || pred.equals("ne"))) {
            String p=op(before,gep+seed), x=op(before,"load i32, ptr "+p);
            if (likelyShort) {
                String start=op(before,"icmp "+pred+" i32 "+(left?x:bound)+", "+(left?bound:x));
                branch(before,start,check,head);
            } else {
                String same=op(before,"icmp eq i32 "+x+", "+bound);
                branch(before,same,head,check);
            }
            inputs.add(edge(seed,before));
            values.add(edge(x,before));
        } else before.lines.add("br label %"+check.name);

        String next=ir.fresh();
        String live=op(check,"phi i32 "+edge(seed,before)+", "+edge(next,batch));
        String first=reverse?op(check,"sub i32 "+live+", "+(w-1)):live;
        String fits=op(check,"icmp ule i32 "+first+", "+(length-w));
        branch(check,fits,batch,fallback);
        String p=op(batch,gep+first);
        String v=op(batch,"load "+vec+", ptr "+p+", align 4");
        if (narrow!=null) v=op(batch,"trunc "+vec+" "+v+" to "+lanes);
        v=op(batch,"freeze "+lanes+" "+v);
        String ok=op(batch,"icmp "+relation+" "+lanes+" "+(left?v:b)+", "+(left?b:v));
        String bits=op(batch,"bitcast "+mask+" "+ok+" to i"+w);
        String all=op(batch,"icmp eq i"+w+" "+bits+", -1");
        batch.lines.add(next+" = "+step+" i32 "+live+", "+w);
        branch(batch,all,check,found);
        String f="@llvm."+(reverse?"ctlz":"cttz")+".i"+w;
        primitives.add("declare i"+w+" "+f+"(i"+w+", i1 immarg)\n");
        String misses=op(found,"xor i"+w+" "+bits+", -1");
        String count=op(found,"call i"+w+" "+f+"(i"+w+" "+misses+", i1 true)");
        if (w<32) count=op(found,"zext i"+w+" "+count+" to i32");
        String result=op(found,step+" i32 "+live+", "+count);
        String at=op(found,gep+result);
        String read=op(found,"load i32, ptr "+at);
        found.lines.add("br label %"+head.name);
        inputs.add(edge(result,found));
        values.add(edge(read,found));

        String scalar=op(fallback,"phi i32 "+edge(live,check)+", "+edge(update,fallback));
        String q=op(fallback,gep+scalar), x=op(fallback,"load i32, ptr "+q);
        String cont=op(fallback,"icmp "+pred+" i32 "+(left?x:bound)+", "+(left?bound:x));
        fallback.lines.add(update+" = "+step+" i32 "+scalar+", 1");
        branch(fallback,cont,fallback,head);
        inputs.add(edge(scalar,fallback));
        values.add(edge(x,fallback));

        head.lines.set(0,index+" = phi i32 "+String.join(", ",inputs));
        head.lines.set(1,load.group(1)+" = phi i32 "+String.join(", ",values));
        head.lines.set(2,addr.group(1)+" = "+gep+index);
        head.lines.set(4,"br label %"+exit.name);
        blocks.remove(body.name);
        for (BasicBlock b0:blocks.values()) {
            List<String> code=new ArrayList<>();
            for (String line:b0.lines) {
                Matcher write=WRITE32.matcher(line);
                if (write.matches() && addr.group(1).equals(write.group(2))) {
                    String local=ir.emit(code,gep+index);
                    line="store i32 "+write.group(1)+", ptr "+local;
                }
                code.add(line);
            }
            b0.lines=code;
        }
        if (exit.predecessors.size()==1 && exit!=before && !exit.lines.get(0).contains(" = phi ")) {
            exit.lines.addAll(0,head.lines.subList(0,4));
            blocks.remove(head.name);
            for (BasicBlock b0:List.of(before,found,fallback))
                b0.lines.set(b0.lines.size()-1,renameValues(terminator(b0),Map.of("%"+head.name,"%"+exit.name)));
        }
        for (BasicBlock b0:List.of(check,batch,found,fallback)) blocks.put(b0.name,b0);
        return true;
    }
}

final class DivisorVectors {
    private static final int WIDTH=16;
    private static final String VECTOR="<"+WIDTH+" x i32>";
    private final Optimizer ir;
    private final StringBuilder globals=new StringBuilder();
    private int count;
    DivisorVectors(Optimizer generator) { ir=generator; }

    String definitions() { return globals.toString(); }
    private String op(BasicBlock b,String rhs) { return ir.emit(b.lines,rhs); }
    private String rhs(String line) { return line.substring(line.indexOf(" = ")+3); }

    boolean attach(Map<String,BasicBlock> prefix, BasicBlock previous, BasicBlock head, BasicBlock stop,
                   String index,int start,int step,Set<String> locals,
                   List<String> check,List<String> body,boolean stopOnTrue) {
        if (count>=4 || step<1 || step>64 || start<2 || start>32767 || check.size()>2 || check.isEmpty()
                || body.size()!=2) return false;
        Matcher rem=BINARY.matcher(rhs(body.get(0)));
        Matcher eq=COMPARE.matcher(rhs(body.get(1)));
        if (!rem.matches() || !rem.group(1).equals("srem") || !rem.group(3).equals(index)
                || locals.contains(rem.group(2)) || !eq.matches() || !body.get(0).startsWith(eq.group(2)+" = ")
                || !eq.group(1).equals(stopOnTrue?"eq":"ne")) return false;
        Integer target=constant(eq.group(3));
        if (target==null || target<0 || target>=start) return false;
        String test=check.get(check.size()-1);
        Matcher guard=COMPARE.matcher(rhs(test));
        if (!guard.matches() || !(guard.group(1).equals("slt") || guard.group(1).equals("sle"))
                || locals.contains(guard.group(3)) || !terminator(head).startsWith("br i1 "+test.split(" = ")[0]+",")) return false;
        String limit=guard.group(3);
        boolean square=check.size()==2;
        if (square && !check.get(0).equals(guard.group(2)+" = mul i32 "+index+", "+index)) return false;
        if (!square && !guard.group(2).equals(index)) return false;
        int chunks=0;
        Integer known=constant(limit);
        while (chunks<32) {
            long last=start+((long)(chunks+1)*WIDTH-1)*step;
            if (last>(square?46340:65535)) break;
            long bound=square?last*last:last;
            if (known!=null && (guard.group(1).equals("slt")?bound>=known:bound>known)) break;
            chunks++;
        }
        if (chunks==0) return false;
        int max=start+(chunks*WIDTH-1)*step;
        String global="@p6.recip."+count++;
        String type="["+chunks+" x "+VECTOR+"]";
        globals.append(global+" = private constant "+type+" [\n");
        for (int j=0;j<chunks;j++) {
            List<String> lanes=new ArrayList<>();
            for (int k=0;k<WIDTH;k++) {
                long divisor=start+(j*WIDTH+k)*step;
                long reciprocal=((1L<<32)+divisor-1)/divisor;
                lanes.add("i32 "+reciprocal);
            }
            globals.append("  "+VECTOR+" <"+String.join(", ",lanes)+">"+(j+1==chunks?"\n":",\n"));
        }
        globals.append("], align 16\n");
        BasicBlock setup=new BasicBlock("p6divsetup"+count);
        BasicBlock enter=new BasicBlock("p6divcheck"+count);
        BasicBlock probe=new BasicBlock("p6divtest"+count);
        previous.lines.set(previous.lines.size()-1,renameValues(terminator(previous),Map.of("%"+head.name,"%"+setup.name)));
        String u=op(setup,"sub i32 "+rem.group(2)+", "+target);
        String safe=op(setup,"icmp ule i32 "+u+", "+(0xffffffffL/max));
        String first=op(setup,"insertelement "+VECTOR+" poison, i32 "+u+", i32 0");
        String values=op(setup,"shufflevector "+VECTOR+" "+first+", "+VECTOR+" poison, "+VECTOR+" zeroinitializer");
        setup.lines.add("br i1 "+safe+", label %"+enter.name+", label %"+head.name);
        String lane=ir.fresh(), div=ir.fresh(), next=ir.fresh(), nextDiv=ir.fresh();
        enter.lines.add(lane+" = phi i32 [ 0, %"+setup.name+" ], [ "+next+", %"+probe.name+" ]");
        enter.lines.add(div+" = phi i32 [ "+start+", %"+setup.name+" ], [ "+nextDiv+", %"+probe.name+" ]");
        String end=op(enter,"add i32 "+div+", "+((WIDTH-1)*step));
        String boundary=square?op(enter,"mul i32 "+end+", "+end):end;
        String range=op(enter,"icmp "+guard.group(1)+" i32 "+boundary+", "+limit);
        String valid=op(enter,"icmp ult i32 "+lane+", "+chunks);
        String full=op(enter,"and i1 "+range+", "+valid);
        enter.lines.add("br i1 "+full+", label %"+probe.name+", label %"+head.name);
        String ptr=op(probe,"getelementptr "+type+", ptr "+global+", i32 0, i32 "+lane);
        String factors=op(probe,"load "+VECTOR+", ptr "+ptr+", align 16");
        String products=op(probe,"mul "+VECTOR+" "+values+", "+factors);
        String hits=op(probe,"icmp ult "+VECTOR+" "+products+", "+factors);
        String bits=op(probe,"bitcast <"+WIDTH+" x i1> "+hits+" to i"+WIDTH);
        String match=op(probe,"icmp ne i"+WIDTH+" "+bits+", 0");
        probe.lines.add(next+" = add i32 "+lane+", 1");
        probe.lines.add(nextDiv+" = add i32 "+div+", "+(WIDTH*step));
        probe.lines.add("br i1 "+match+", label %"+stop.name+", label %"+enter.name);
        String phi=head.lines.get(0);
        String from="[ "+start+", %"+previous.name+" ]";
        if (!phi.contains(from)) throw new IllegalStateException();
        head.lines.set(0,phi.replace(from,"[ "+start+", %"+setup.name+" ], [ "+div+", %"+enter.name+" ]"));
        for (BasicBlock block:List.of(setup,enter,probe)) prefix.put(block.name,block);
        return true;
    }
}
