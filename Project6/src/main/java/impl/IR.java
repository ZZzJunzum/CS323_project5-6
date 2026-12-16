package impl;

import java.util.*;
import java.util.regex.*;

// Shared types, CFG edges and operations on the exact IR syntax emitted by this compiler.
final class IR {
    private IR() {}
    static final Type INT = new Type("i32", null, List.of());
    record Field(String name, Type type) {}
    record Type(String llvm, Type element, List<Field> fields) {}
    static final Pattern REGISTER = Pattern.compile("%[A-Za-z_.$][A-Za-z0-9_.$]*");
    static final Pattern TARGET = Pattern.compile("label %([A-Za-z0-9_.$]+)");
    static final Pattern SLOT = Pattern.compile("(%v[0-9]+) = alloca i32");
    static final Pattern LOAD = Pattern.compile("(%v[0-9]+) = load i32, ptr (%v[0-9]+)");
    static final Pattern STORE = Pattern.compile("store i32 ([^,]+), ptr (%v[0-9]+)");
    static final Pattern INCOMING = Pattern.compile("\\[ (<[^>]+>|[^,]+), %([^ ]+) \\]");
    static final Pattern BINARY = Pattern.compile("(add|sub|mul|sdiv|srem|shl) i32 ([^,]+), (.+)");
    static final Pattern COMPARE = Pattern.compile("icmp (eq|ne|slt|sle|sgt|sge) i32 ([^,]+), (.+)");
    static final Pattern EXTEND = Pattern.compile("zext i1 (.+) to i32");

    static final class BasicBlock {
        final String name;
        final List<BasicBlock> predecessors = new ArrayList<>();
        final Map<String, String> finalValues = new LinkedHashMap<>();
        final Map<String, String> entryValues = new LinkedHashMap<>();
        final List<Phi> phis = new ArrayList<>();
        List<String> lines = new ArrayList<>();
        BasicBlock(String name) { this.name = name; }
    }

    static final class Phi {
        final String name;
        final Map<String, String> inputs = new LinkedHashMap<>();
        Phi(String name) { this.name = name; }
        String render() {
            List<String> values = new ArrayList<>();
            inputs.forEach((block, value) -> values.add("[ " + value + ", %" + block + " ]"));
            return name + " = phi i32 " + String.join(", ", values);
        }
    }

    static final Pattern COND = Pattern.compile("br i1 (%\\w+), label %(\\w+), label %(\\w+)");
    static final Pattern RECORD_ARRAY = Pattern.compile("(%v\\d+) = alloca \\[(\\d+) x %struct\\.(\\w+)\\]");
    static final Pattern RECORD_ITEM = Pattern.compile("(%\\w+) = getelementptr \\[\\d+ x %struct\\.\\w+\\], ptr (%\\w+), i32 0, i32 (.+)");
    static final Pattern RECORD_FIELD = Pattern.compile("(%\\w+) = getelementptr %struct\\.\\w+, ptr (%\\w+), i32 0, i32 (\\d+)");
    static String terminator(BasicBlock b) {
        return b.lines.get(b.lines.size() - 1);
    }

    static boolean safeArithmetic(String rhs) {
        if (!reusable(rhs)) return false;
        if (!rhs.startsWith("sdiv ") && !rhs.startsWith("srem ")) return true;
        Matcher op=BINARY.matcher(rhs);
        Integer d=op.matches()?constant(op.group(3)):null;
        return d!=null && d!=0 && d!=-1;
    }

    static String edgeValue(String line, String pred) {
        Matcher m = INCOMING.matcher(line);
        while (m.find()) if (m.group(2).equals(pred)) return m.group(1);
        return null;
    }

    static final Pattern READ32 = Pattern.compile("(%\\w+) = load i32, ptr (\\S+)");
    static final Pattern WRITE32 = Pattern.compile("store i32 ([^,]+), ptr (\\S+)");

    static Integer constant(String value) {
        if (!value.matches("-?[0-9]+")) return null;
        try { return (int) Long.parseLong(value); }
        catch (NumberFormatException exception) { return null; }
    }

    static List<String> successors(BasicBlock block) {
        List<String> result = new ArrayList<>();
        Matcher target = TARGET.matcher(block.lines.get(block.lines.size() - 1));
        while (target.find()) if (!result.contains(target.group(1))) result.add(target.group(1));
        return result;
    }

    static String renameValues(String text, Map<String, String> names) {
        Matcher matcher = REGISTER.matcher(text);
        StringBuilder output = new StringBuilder();
        while (matcher.find()) matcher.appendReplacement(output, Matcher.quoteReplacement(names.getOrDefault(matcher.group(), matcher.group())));
        matcher.appendTail(output);
        return output.toString();
    }

    static void rebuildPredecessors(Map<String, BasicBlock> blocks) {
        for (BasicBlock block : blocks.values()) block.predecessors.clear();
        for (BasicBlock block : blocks.values()) for (String name : successors(block))
            blocks.get(name).predecessors.add(block);
    }

    static Map<String, Set<String>> dominators(Map<String, BasicBlock> blocks) {
        Map<String, Set<String>> result = new LinkedHashMap<>();
        String entry = blocks.keySet().iterator().next();
        for (String name : blocks.keySet())
            result.put(name, name.equals(entry) ? new LinkedHashSet<>(List.of(entry)) : new LinkedHashSet<>(blocks.keySet()));
        boolean changed;
        do {
            changed = false;
            for (BasicBlock block : blocks.values()) {
                if (block.name.equals(entry)) continue;
                Set<String> set = new LinkedHashSet<>(blocks.keySet());
                for (BasicBlock predecessor : block.predecessors) set.retainAll(result.get(predecessor.name));
                set.add(block.name);
                if (!set.equals(result.get(block.name))) { result.put(block.name, set); changed = true; }
            }
        } while (changed);
        return result;
    }

    record Span(long lo, long hi) {
        static final Span FULL=new Span(Integer.MIN_VALUE,Integer.MAX_VALUE);
        static final Span COUNT=new Span(0,Integer.MAX_VALUE);
        static Span of(long lo,long hi) {
            return lo<Integer.MIN_VALUE || hi>Integer.MAX_VALUE ? FULL : new Span(lo,hi);
        }
        static Span get(Map<String,Span> known,String value) {
            Integer n=constant(value);
            return n==null ? known.getOrDefault(value,FULL) : new Span(n,n);
        }
        Span union(Span other) { return new Span(Math.min(lo,other.lo),Math.max(hi,other.hi)); }
        long magnitude() { return Math.max(Math.abs(lo),Math.abs(hi)); }
        Span product(Span v) {
            long a=lo*v.lo, b=hi*v.lo, c=lo*v.hi, d=hi*v.hi;
            return of(Math.min(Math.min(a,b),Math.min(c,d)),Math.max(Math.max(a,b),Math.max(c,d)));
        }
        static Span infer(Map<String,Span> known,String rhs) {
            Matcher op=BINARY.matcher(rhs);
            if (op.matches()) {
                Span a=get(known,op.group(2)), b=get(known,op.group(3));
                return switch(op.group(1)) {
                    case "add" -> of(a.lo+b.lo,a.hi+b.hi);
                    case "sub" -> of(a.lo-b.hi,a.hi-b.lo);
                    case "mul" -> a.product(b);
                    case "shl" -> b.lo==b.hi && b.lo>=0 && b.hi<32
                            ? of(a.lo<<b.lo,a.hi<<b.lo) : FULL;
                    case "srem" -> b.magnitude()==0 ? FULL :
                            new Span(Math.max(Math.min(a.lo,0),1-b.magnitude()),
                                     Math.min(Math.max(a.hi,0),b.magnitude()-1));
                    case "sdiv" -> b.lo==b.hi && b.lo>0 ? of(a.lo/b.lo,a.hi/b.lo)
                            : of(-a.magnitude(),a.magnitude());
                    default -> FULL;
                };
            }
            if (rhs.startsWith("phi i32 ")) {
                Span range=null;
                Matcher m=INCOMING.matcher(rhs);
                while(m.find()) {
                    Span x=get(known,m.group(1));
                    range=range==null?x:range.union(x);
                }
                return range==null?FULL:range;
            }
            Matcher choice=CHOICE.matcher(rhs);
            if (choice.matches()) return get(known,choice.group(2)).union(get(known,choice.group(3)));
            return EXTEND.matcher(rhs).matches() ? new Span(0,1) : FULL;
        }
    }

    record Loop(BasicBlock before, BasicBlock head, BasicBlock body,
                        Map<String,String> initial, Map<String,String> next, String index, String limit) {
        String start() { return initial.get(index); }
        List<String> instructions() { return body.lines.subList(0,body.lines.size()-1); }
        String condition() { return head.lines.get(head.lines.size()-2).split(" = ",2)[0]; }
    }

    static final String V4 = "<4 x i32>";
    static final Pattern VEC_BIT = Pattern.compile("(and|or|lshr) i32 ([^,]+), (.+)");
    static final Pattern VEC_UNSIGNED = Pattern.compile("icmp (ule|ugt) i32 ([^,]+), (.+)");
    static final Pattern ARRAY_GEP = Pattern.compile("getelementptr (\\[\\d+ x i32\\]), ptr ([^,]+), i32 0, i32 (.+)");
    static final Pattern VECTOR_LOAD = Pattern.compile("load i32, ptr (%\\w+)");
    static final Pattern VECTOR_STORE = Pattern.compile("store i32 ([^,]+), ptr (%\\w+)");
    static final Pattern CHOICE = Pattern.compile("select i1 (%\\w+), i32 ([^,]+), i32 (.+)");
    static final Pattern LOGIC = Pattern.compile("select i1 (%\\w+), i1 ([^,]+), i1 (.+)");

    record Winner(String value,String position,String predicate,boolean last,String candidate) {
        boolean includes(String name) { return name.equals(value) || name.equals(position); }
        String startPosition(Loop l,boolean reverse) {
            if (!last) return l.initial.get(position);
            return Integer.toString(reverse?Integer.MAX_VALUE:Integer.MIN_VALUE);
        }
    }

    static final Pattern POINTER_CHOICE=Pattern.compile("(%\\w+) = select i1 (%\\w+), ptr ([^,]+), ptr (\\S+)");
    static boolean reusable(String rhs) {
        return rhs.startsWith("add ") || rhs.startsWith("sub ") || rhs.startsWith("mul ")
                || rhs.startsWith("sdiv ") || rhs.startsWith("srem ") || rhs.startsWith("shl ")
                || rhs.startsWith("icmp ") || rhs.startsWith("zext ") || rhs.startsWith("getelementptr ")
                || rhs.startsWith("sext ") || rhs.startsWith("trunc ") || rhs.startsWith("ashr ")
                || rhs.startsWith("lshr ") || rhs.startsWith("and ") || rhs.startsWith("xor ")
                || rhs.startsWith("select ");
    }

}
