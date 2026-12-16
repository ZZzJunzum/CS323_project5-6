package impl;

import generated.Splc;
import generated.SplcBaseVisitor;
import impl.IRGenerator.BasicBlock;
import java.util.*;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Deque;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.regex.*;
import java.util.regex.Matcher;
import java.util.regex.Pattern;
import static impl.IRGenerator.*;

public class IRGenerator extends SplcBaseVisitor<Void> {
    private final StringBuilder ir = new StringBuilder();
    private final StringBuilder allocations = new StringBuilder();
    private final Map<String, Type> structs = new LinkedHashMap<>();
    private final Map<String, Function> functions = new LinkedHashMap<>();
    private final Deque<Map<String, Value>> scopes = new ArrayDeque<>();
    private static final Type INT = new Type("i32", null, List.of());
    private int nextValue;
    private int nextLabel;
    private String currentLabel;
    private boolean terminated;

    private record Field(String name, Type type) {}
    private record Type(String llvm, Type element, List<Field> fields) {}
    private record Function(Type result, List<Type> parameters) {}
    private record Value(Type type, String operand, boolean address) {}

    protected void emit(String line) { ir.append(line).append('\n'); }

    public String generate(Splc.ProgramContext tree) {
        ir.setLength(0);
        allocations.setLength(0);
        structs.clear();
        functions.clear();
        scopes.clear();
        nextValue = 0;
        nextLabel = 0;
        shortCalls.clear();
        scopes.push(new LinkedHashMap<>());
        functions.put("read", new Function(INT, List.of()));
        functions.put("write", new Function(INT, List.of(INT)));
        functions.put("__spl_pow", new Function(INT, List.of(INT, INT)));
        emit("declare i32 @read()");
        emit("declare i32 @write(i32)");
        emit("declare i32 @__spl_pow(i32, i32)");
        visit(tree);
        return optimize(ir.toString());
    }

    private Type type(Splc.TypeContext ctx) {
        return ctx.INT() != null ? INT : structs.get(ctx.Identifier().getText());
    }

    private Type declaredType(Splc.VariableDeclContext ctx) {
        Type result = type(ctx.type());
        for (int i = ctx.arrayDimension().size() - 1; i >= 0; i--)
            result = new Type("[" + ctx.arrayDimension(i).Number().getText() + " x " + result.llvm() + "]", result, List.of());
        return result;
    }

    private String temporary() { return "%v" + nextValue++; }
    private String label() { return "b" + nextLabel++; }

    private String instruction(String text) {
        String result = temporary();
        emit("  " + result + " = " + text);
        return result;
    }

    private void start(String name) {
        emit(name + ":");
        currentLabel = name;
        terminated = false;
    }

    private void jump(String target) {
        emit("  br label %" + target);
        terminated = true;
    }

    private void branch(String condition, String yes, String no) {
        emit("  br i1 " + condition + ", label %" + yes + ", label %" + no);
        terminated = true;
    }

    private Value allocate(Type type) {
        String name = temporary();
        allocations.append("  ").append(name).append(" = alloca ").append(type.llvm()).append('\n');
        return new Value(type, name, true);
    }

    private Value load(Value value) {
        if (!value.address()) return value;
        return new Value(value.type(), instruction("load " + value.type().llvm() + ", ptr " + value.operand()), false);
    }

    private void store(Value value, Value destination) {
        value = load(value);
        emit("  store " + value.type().llvm() + " " + value.operand() + ", ptr " + destination.operand());
    }

    private Value address(Value value) {
        if (value.address()) return value;
        Value destination = allocate(value.type());
        store(value, destination);
        return destination;
    }

    private Value resolve(String name) {
        for (var scope : scopes) {
            Value value = scope.get(name);
            if (value != null) return value;
        }
        throw new IllegalStateException(name);
    }

    private String truth(Value value) {
        value = load(value);
        return instruction("icmp ne i32 " + value.operand() + ", 0");
    }

    private Value integerBoolean(String operand) {
        return new Value(INT, instruction("zext i1 " + operand + " to i32"), false);
    }

    @Override public Void visitProgram(Splc.ProgramContext ctx) {
        for (var definition : ctx.globalDef()) visit(definition);
        return null;
    }

    @Override public Void visitStructDef(Splc.StructDefContext ctx) {
        List<Field> fields = new ArrayList<>();
        List<String> llvmFields = new ArrayList<>();
        for (var field : ctx.fieldDef()) {
            var declaration = field.variableDecl();
            Type type = declaredType(declaration);
            fields.add(new Field(declaration.Identifier().getText(), type));
            llvmFields.add(type.llvm());
        }
        String name = ctx.Identifier().getText();
        Type result = new Type("%struct." + name, null, fields);
        structs.put(name, result);
        emit(result.llvm() + " = type { " + String.join(", ", llvmFields) + " }");
        return null;
    }

    @Override public Void visitGlobalVarDef(Splc.GlobalVarDefContext ctx) {
        var declaration = ctx.variableDecl();
        Type type = declaredType(declaration);
        String name = declaration.Identifier().getText();
        String operand = "@global." + name;
        emit(operand + " = global " + type.llvm() + " zeroinitializer");
        scopes.peek().put(name, new Value(type, operand, true));
        return null;
    }

    @Override public Void visitFunctionDef(Splc.FunctionDefContext ctx) {
        Type result = type(ctx.type());
        List<Type> parameters = new ArrayList<>();
        List<String> signature = new ArrayList<>();
        if (ctx.parameterList() != null) {
            for (var parameter : ctx.parameterList().parameter()) {
                Type type = declaredType(parameter.variableDecl());
                signature.add((type.element() == null ? type.llvm() : "ptr") + " %arg" + parameters.size());
                parameters.add(type);
            }
        }
        String name = ctx.Identifier().getText();
        functions.put(name, new Function(result, parameters));
        emit("define " + result.llvm() + " @" + name + "(" + String.join(", ", signature) + ") {");
        start("entry");
        int allocationPoint = ir.length();
        allocations.setLength(0);
        scopes.push(new LinkedHashMap<>());
        for (int i = 0; i < parameters.size(); i++) {
            Type type = parameters.get(i);
            Value slot;
            if (type.element() != null) slot = new Value(type, "%arg" + i, true);
            else {
                slot = allocate(type);
                store(new Value(type, "%arg" + i, false), slot);
            }
            scopes.peek().put(ctx.parameterList().parameter(i).variableDecl().Identifier().getText(), slot);
        }
        statements(ctx.block());
        if (!terminated) emit("  ret " + result.llvm() + " zeroinitializer");
        scopes.pop();
        emit("}");
        ir.insert(allocationPoint, allocations);
        return null;
    }

    private void statements(Splc.BlockContext ctx) {
        for (var statement : ctx.statement()) {
            if (terminated) break;
            visit(statement);
        }
    }

    @Override public Void visitBlock(Splc.BlockContext ctx) {
        scopes.push(new LinkedHashMap<>());
        statements(ctx);
        scopes.pop();
        return null;
    }

    @Override public Void visitLocalVarDef(Splc.LocalVarDefContext ctx) {
        var declaration = ctx.variableDecl();
        Value slot = allocate(declaredType(declaration));
        scopes.peek().put(declaration.Identifier().getText(), slot);
        if (ctx.expression() != null) store(expression(ctx.expression()), slot);
        return null;
    }

    @Override public Void visitReturnStatement(Splc.ReturnStatementContext ctx) {
        Value value = load(expression(ctx.expression()));
        emit("  ret " + value.type().llvm() + " " + value.operand());
        terminated = true;
        return null;
    }

    private void branchOn(Splc.ExpressionContext expr, String yes, String no) {
        if (expr.LPAREN()!=null && expr.Identifier()==null) {
            branchOn(expr.expression(0),yes,no);
        } else if (expr.AND()!=null || expr.OR()!=null) {
            boolean and=expr.AND()!=null;
            String rhs=label();
            branchOn(expr.expression(0),and?rhs:yes,and?no:rhs);
            start(rhs);
            branchOn(expr.expression(1),yes,no);
        } else {
            branch(truth(expression(expr)),yes,no);
        }
    }

    @Override public Void visitIfStatement(Splc.IfStatementContext ctx) {

        String condition=truth(expression(ctx.expression()));
        String yes = label();
        String no = label();
        String done = label();
        branch(condition,yes,no);
        start(yes);
        visit(ctx.block(0));
        if (!terminated) jump(done);
        start(no);
        if (ctx.block().size() > 1) visit(ctx.block(1));
        if (!terminated) jump(done);
        start(done);
        return null;
    }

    @Override public Void visitWhileStatement(Splc.WhileStatementContext ctx) {
        String test = label();
        String body = label();
        String done = label();
        jump(test);
        start(test);
        branchOn(ctx.expression(),body,done);
        start(body);
        visit(ctx.block());
        if (!terminated) jump(test);
        start(done);
        return null;
    }

    @Override public Void visitExpression(Splc.ExpressionContext ctx) {
        expression(ctx);
        return null;
    }

    private Value expression(Splc.ExpressionContext ctx) {
        if (ctx.Number() != null) return new Value(INT, ctx.Number().getText(), false);
        if (ctx.Identifier() != null && ctx.DOT() == null) {
            String name = ctx.Identifier().getText();
            if (ctx.LPAREN() == null) return resolve(name);
            Function function = functions.get(name);
            List<String> arguments = new ArrayList<>();
            if (ctx.argumentList() != null) {
                for (int i = 0; i < ctx.argumentList().expression().size(); i++) {
                    Value argument = expression(ctx.argumentList().expression(i));
                    Type type = function.parameters().get(i);
                    if (type.element() != null) arguments.add("ptr " + address(argument).operand());
                    else arguments.add(type.llvm() + " " + load(argument).operand());
                }
            }
            return new Value(function.result(), instruction("call " + function.result().llvm() + " @" + name + "(" + String.join(", ", arguments) + ")"), false);
        }
        if (ctx.LBRACK() != null) {
            Value base = address(expression(ctx.expression(0)));
            Value index = load(expression(ctx.expression(1)));
            String pointer = instruction("getelementptr " + base.type().llvm() + ", ptr " + base.operand() + ", i32 0, i32 " + index.operand());
            return new Value(base.type().element(), pointer, true);
        }
        if (ctx.DOT() != null) {
            Value base = address(expression(ctx.expression(0)));
            String name = ctx.Identifier().getText();
            int index = 0;
            while (!base.type().fields().get(index).name().equals(name)) index++;
            Field field = base.type().fields().get(index);
            String pointer = instruction("getelementptr " + base.type().llvm() + ", ptr " + base.operand() + ", i32 0, i32 " + index);
            return new Value(field.type(), pointer, true);
        }
        if (ctx.LPAREN() != null) return expression(ctx.expression(0));
        if (ctx.ASSIGN() != null) {
            Value destination = expression(ctx.expression(0));
            Value value = load(expression(ctx.expression(1)));
            store(value, destination);
            return value;
        }
        Value left = load(expression(ctx.expression(0)));
        if (ctx.expression().size() == 1) {
            if (ctx.PLUS() != null) return left;
            if (ctx.MINUS() != null) return new Value(INT, instruction("sub i32 0, " + left.operand()), false);
            return integerBoolean(instruction("icmp eq i32 " + left.operand() + ", 0"));
        }
        if (ctx.AND() != null || ctx.OR() != null) {
            boolean and = ctx.AND() != null;
            String condition = truth(left);
            String origin = currentLabel;
            String rhs = label();
            String done = label();
            branch(condition, and ? rhs : done, and ? done : rhs);
            start(rhs);
            String right = truth(expression(ctx.expression(1)));
            String rightBlock = currentLabel;
            jump(done);
            start(done);
            String merged = instruction("phi i1 [ " + (and ? "false" : "true") + ", %" + origin + " ], [ " + right + ", %" + rightBlock + " ]");
            return integerBoolean(merged);
        }
        Value right = load(expression(ctx.expression(1)));
        String operator = ctx.getChild(1).getText();
        if (operator.equals("^"))
            return new Value(INT, instruction("call i32 @__spl_pow(i32 " + left.operand() + ", i32 " + right.operand() + ")"), false);
        String opcode = switch (operator) {
            case "+" -> "add";
            case "-" -> "sub";
            case "*" -> "mul";
            case "/" -> "sdiv";
            case "%" -> "srem";
            case "<" -> "icmp slt";
            case "<=" -> "icmp sle";
            case ">" -> "icmp sgt";
            case ">=" -> "icmp sge";
            case "==" -> "icmp eq";
            case "!=" -> "icmp ne";
            default -> throw new IllegalStateException(operator);
        };
        String value = instruction(opcode + " i32 " + left.operand() + ", " + right.operand());
        return opcode.startsWith("icmp") ? integerBoolean(value) : new Value(INT, value, false);
    }
    static final Pattern REGISTER = Pattern.compile("%[A-Za-z_.$][A-Za-z0-9_.$]*");
    private static final Pattern TARGET = Pattern.compile("label %([A-Za-z0-9_.$]+)");
    private static final Pattern SLOT = Pattern.compile("(%v[0-9]+) = alloca i32");
    private static final Pattern LOAD = Pattern.compile("(%v[0-9]+) = load i32, ptr (%v[0-9]+)");
    private static final Pattern STORE = Pattern.compile("store i32 ([^,]+), ptr (%v[0-9]+)");
    private static final Pattern INCOMING = Pattern.compile("\\[ (<[^>]+>|[^,]+), %([^ ]+) \\]");
    static final Pattern BINARY = Pattern.compile("(add|sub|mul|sdiv|srem|shl) i32 ([^,]+), (.+)");
    static final Pattern COMPARE = Pattern.compile("icmp (eq|ne|slt|sle|sgt|sge) i32 ([^,]+), (.+)");
    private static final Pattern EXTEND = Pattern.compile("zext i1 (.+) to i32");
    private int nextPhi;
    private int nextOptimized;
    private DivisorVectors divisors;
    private GuardedScan scans;
    private RecursionCache cache;
    private MatrixLayout matrices;
    private final Map<String,Span> privateLoads=new LinkedHashMap<>();
    private final Map<String,Span> globalRanges=new LinkedHashMap<>();

    static final class BasicBlock {
        final String name;
        final List<BasicBlock> predecessors = new ArrayList<>();
        final Map<String, String> finalValues = new LinkedHashMap<>();
        final Map<String, String> entryValues = new LinkedHashMap<>();
        final List<Phi> phis = new ArrayList<>();
        List<String> lines = new ArrayList<>();
        BasicBlock(String name) { this.name = name; }
    }

    private static final class Phi {
        final String name;
        final Map<String, String> inputs = new LinkedHashMap<>();
        Phi(String name) { this.name = name; }
        String render() {
            List<String> values = new ArrayList<>();
            inputs.forEach((block, value) -> values.add("[ " + value + ", %" + block + " ]"));
            return name + " = phi i32 " + String.join(", ", values);
        }
    }

    ScalarCalls scalarCalls;
    private CompactStorage compact;

    private String optimize(String module) {
        StringBuilder output = new StringBuilder();
        Map<String, InlineFunction> candidates = new LinkedHashMap<>();
        divisors=new DivisorVectors(this);
        scalarCalls=new ScalarCalls();
        compact=new CompactStorage();
        CallSpecializer specializer=new CallSpecializer(scalarCalls);
        cache=new RecursionCache();
        String[] lines = module.split("\n");
        boundGlobalArrays(lines);
        scans=new GuardedScan(this,lines);
        matrices=new MatrixLayout(this,lines);
        for (int i = 0; i < lines.length; i++) {
            output.append(lines[i]).append('\n');
            if (!lines[i].startsWith("define ")) continue;
            String header = lines[i];
            scans.sentinel.enter(header);
            matrices.enter(header);
            List<String> body = new ArrayList<>();
            while (!lines[++i].equals("}")) body.add(lines[i].trim());
            nextOptimized = 0;
            String optimized = optimizeFunction(localizeGlobals(splitAggregates(splitRecordArrays(body))), false);
            List<String> expanded = inlineCalls(optimized, candidates);
            scalarCalls.register(header,expanded);
            expanded.replaceAll(specializer::rewrite);
            specializer.register(header,expanded,nextOptimized);
            registerInline(header, String.join("\n",expanded), candidates);
            List<String> lowered=loopifyTailCalls(header,expanded);
            lowered=new UnwindLoop(this).apply(header,lowered);
            if (!cache.reusableTree(header,lowered)) lowered=new LeafCalls(this).expand(header,lowered);
            cache.lanes.enter(header);
            optimized = optimizeFunction(lowered, true);
            String finalBody=cache.instrument(header,lowered,optimized);
            registerShortLoop(header,finalBody);
            output.append(finalBody).append("}\n");
        }
        for (CallSpecializer.Copy copy:specializer.generated()) {
            nextOptimized=copy.fresh();
            scans.sentinel.enter(copy.header());
            matrices.enter(copy.header());
            output.append(copy.header()).append('\n');
            cache.lanes.enter(copy.header());
            output.append(optimizeFunction(copy.lines(),true)).append("}\n");
        }
        String result=output.append(cache.definitions()).append(scalarCalls.definitions())
                .append(divisors.definitions()).append(scans.definitions()).toString();
        if (result.contains("call i32 @__spl_pow("))
            result=result.replace("call i32 @__spl_pow(","call i32 @p6.binary.pow(")+powerHelper();
        return compact.apply(cache.lanes.apply(result));
    }

    private static final Pattern GLOBAL_INT = Pattern.compile("(?:.* = load i32|store i32 [^,]+), ptr (@global\\.[A-Za-z0-9_]+)");
    private static final Pattern POWER = Pattern.compile("(%\\w+) = call i32 @__spl_pow\\(i32 ([^,]+), i32 ([^,)]+)\\)");
    static final Pattern COND = Pattern.compile("br i1 (%\\w+), label %(\\w+), label %(\\w+)");

    private static final Pattern FIXED_FIELD = Pattern.compile("(%v\\d+) = getelementptr .+, ptr (%v\\d+), i32 0, i32 (\\d+)");
    private static final Pattern AGGREGATE = Pattern.compile("(%v\\d+) = alloca (?:\\[.+\\]|%struct\\.\\w+)");

    static final Pattern RECORD_ARRAY = Pattern.compile("(%v\\d+) = alloca \\[(\\d+) x %struct\\.(\\w+)\\]");
    static final Pattern RECORD_ITEM = Pattern.compile("(%\\w+) = getelementptr \\[\\d+ x %struct\\.\\w+\\], ptr (%\\w+), i32 0, i32 (.+)");
    static final Pattern RECORD_FIELD = Pattern.compile("(%\\w+) = getelementptr %struct\\.\\w+, ptr (%\\w+), i32 0, i32 (\\d+)");

    private List<String> splitRecordArrays(List<String> body) {
        record Stream(String shape,Map<String,String> fields) {}
        record Item(String base,String index) {}
        Map<String,Stream> streams=new LinkedHashMap<>();
        for (String line:body) {
            Matcher alloc=RECORD_ARRAY.matcher(line);
            if (!alloc.matches()) continue;
            Type record=structs.get(alloc.group(3));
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
                if (s!=null) s.fields().computeIfAbsent(field.group(3),k->temporary());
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

    private List<String> splitAggregates(List<String> body) {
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
                substitute.put(field,slots.get(base).computeIfAbsent(gep.group(3),k->temporary()));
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

    private List<String> loopifyTailCalls(String header, List<String> body) {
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
        String top="p6tail"+nextOptimized++;
        Map<String,String> names=new LinkedHashMap<>();
        names.put("%entry","%"+top);
        for (int i=0;i<arity;i++) names.put("%arg"+i,optimizedName());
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

    private List<String> localizeGlobals(List<String> body) {
        Map<String,String> slots = new LinkedHashMap<>();
        Set<String> written = new LinkedHashSet<>();
        for (String line : body) {
            if (line.contains(" = call ") && !line.contains(" @read(") && !line.contains(" @write(")
                    && !line.contains(" @__spl_pow(")) return body;
            Matcher access = GLOBAL_INT.matcher(line);
            if (!access.matches()) continue;
            slots.computeIfAbsent(access.group(1), k -> temporary());
            if (line.startsWith("store ")) written.add(access.group(1));
        }
        if (slots.isEmpty()) return body;
        List<String> result = new ArrayList<>();
        result.add(body.get(0));
        slots.forEach((global, slot) -> {
            result.add(slot + " = alloca i32");
            String initial = appendInstruction(result, "load i32, ptr " + global);
            result.add("store i32 " + initial + ", ptr " + slot);
        });
        for (String line : body.subList(1, body.size())) {
            Matcher access = GLOBAL_INT.matcher(line);
            if (access.matches()) line = line.substring(0, access.start(1)) + slots.get(access.group(1));
            if (line.startsWith("ret ")) for (String global : written) {
                String current = temporary();
                result.add(current + " = load i32, ptr " + slots.get(global));
                result.add("store i32 " + current + ", ptr " + global);
            }
            result.add(line);
        }
        return result;
    }

    private String powerHelper() {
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
        if (range.hi<0) return "0";
        if (base!=null && base==0) {
            String zero=appendInstruction(out,"icmp eq i32 "+e+", 0");
            return appendInstruction(out,"zext i1 "+zero+" to i32");
        }
        if (base!=null && Integer.bitCount(Math.abs(base))==1) {
            int shift=Integer.numberOfTrailingZeros(base);
            String result="1";
            if (shift>0) {
                String n=appendInstruction(out,"mul i32 "+e+", "+shift);
                String amount=appendInstruction(out,"and i32 "+n+", 31");
                result=appendInstruction(out,"shl i32 1, "+amount);
            }
            if (base<0) {
                String bit=appendInstruction(out,"and i32 "+e+", 1");
                String odd=appendInstruction(out,"icmp ne i32 "+bit+", 0");
                String negative=appendInstruction(out,"sub i32 0, "+result);
                result=appendInstruction(out,"select i1 "+odd+", i32 "+negative+", i32 "+result);
            }
            String check=appendInstruction(out,shift==0?"icmp sge i32 "+e+", 0":
                    "icmp ult i32 "+e+", "+(1+31/shift));
            return appendInstruction(out,"select i1 "+check+", i32 "+result+", i32 0");
        }
        if (range.hi>255) return null;
        String result="1", factor=x;
        for (int mask=1;mask<=range.hi;mask*=2) {
            String bit=appendInstruction(out,"and i32 "+e+", "+mask);
            String used=appendInstruction(out,"icmp ne i32 "+bit+", 0");
            String term=appendInstruction(out,"select i1 "+used+", i32 "+factor+", i32 1");
            result=result.equals("1")?term:appendInstruction(out,"mul i32 "+result+", "+term);
            if (2*mask<=range.hi) factor=appendInstruction(out,"mul i32 "+factor+", "+factor);
        }
        if (range.lo>=0) return result;
        String valid=appendInstruction(out,"icmp sge i32 "+e+", 0");
        return appendInstruction(out,"select i1 "+valid+", i32 "+result+", i32 0");
    }

    private void expandPowers(java.util.Collection<BasicBlock> blocks) {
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
                            : appendInstruction(out, "mul i32 " + product + ", " + factor);
                    if (n > 1) factor = appendInstruction(out, "mul i32 " + factor + ", " + factor);
                }
                out.add(m.group(1) + " = add i32 " + product + ", 0");
            }
            b.lines = out;
        }
    }

    static String terminator(BasicBlock b) {
        return b.lines.get(b.lines.size() - 1);
    }

    private boolean safeArithmetic(String rhs) {
        if (!reusable(rhs)) return false;
        if (!rhs.startsWith("sdiv ") && !rhs.startsWith("srem ")) return true;
        Matcher op=BINARY.matcher(rhs);
        Integer d=op.matches()?constant(op.group(3)):null;
        return d!=null && d!=0 && d!=-1;
    }

    private boolean speculatable(BasicBlock b) {
        if (b.predecessors.size() != 1 || b.lines.size() > 16) return false;
        for (String line : b.lines.subList(0,b.lines.size()-1)) {
            int at = line.indexOf(" = ");
            if (at < 0) return false;
            String rhs = line.substring(at + 3);
            if (!safeArithmetic(rhs)) return false;
        }
        return true;
    }

    private List<String> guardedArithmetic(BasicBlock arm,String flag,boolean left,boolean allow,ProvenRead witness) {
        if (arm.predecessors.size()!=1 || arm.lines.size()>16) return null;
        List<String> out=new ArrayList<>();
        Map<String,String> nonzero=new LinkedHashMap<>();
        for (String line:arm.lines.subList(0,arm.lines.size()-1)) {
            int eq=line.indexOf(" = ");
            if (eq<0) return null;
            String rhs=line.substring(eq+3);
            if (safeArithmetic(rhs)) { out.add(line); continue; }
            Matcher read=READ32.matcher(line);
            if (allow && read.matches() && witness.permits(arm,read.group(2))) {
                if (witness.slowFeedback(arm)) return null;
                out.add(line);
                continue;
            }
            if (allow && read.matches() && witness.feedsDivisions(arm)) return null;
            if (allow && read.matches()) {
                String ptr=read.group(2),safe=witness.substitute(arm,ptr);
                if (safe==null) return null;
                String chosen=appendInstruction(out,"select i1 "+flag+", ptr "+(left?ptr:safe)+", ptr "+(left?safe:ptr));
                out.add(read.group(1)+" = load i32, ptr "+chosen);
                continue;
            }
            Matcher op=BINARY.matcher(rhs);
            if (!allow || arm.lines.size()>5 || !op.matches()
                    || !(op.group(1).equals("sdiv") || op.group(1).equals("srem")) || !op.group(3).startsWith("%"))
                return null;
            String guard=nonzero.computeIfAbsent(op.group(3),d->appendInstruction(out,
                    "select i1 "+flag+", i32 "+(left?d:"1")+", i32 "+(left?"1":d)));
            out.add(line.substring(0,eq)+" = "+op.group(1)+" i32 "+op.group(2)+", "+guard);
        }
        return out;
    }

    static String edgeValue(String line, String pred) {
        Matcher m = INCOMING.matcher(line);
        while (m.find()) if (m.group(2).equals(pred)) return m.group(1);
        return null;
    }

    private void absorb(Map<String,BasicBlock> blocks, BasicBlock b, BasicBlock child, List<String> tail) {
        b.lines.remove(b.lines.size()-1);
        b.lines.addAll(tail);
        for (String succ : successors(b)) {
            List<String> lines = blocks.get(succ).lines;
            for (int i=0; i<lines.size() && lines.get(i).contains(" = phi "); i++)
                lines.set(i, lines.get(i).replace(", %" + child.name + " ]", ", %" + b.name + " ]"));
        }
        blocks.remove(child.name);
    }

    static final Pattern READ32 = Pattern.compile("(%\\w+) = load i32, ptr (\\S+)");
    static final Pattern WRITE32 = Pattern.compile("store i32 ([^,]+), ptr (\\S+)");

    private Map<String,String> knownMemory(BasicBlock block, Map<String,String> initial, Map<String,String> aliases) {
        Map<String,String> known = new LinkedHashMap<>(initial);
        for (String line : block.lines) {
            if (line.contains(" = call ") || line.startsWith("store ")) {
                known.clear();
                Matcher write=WRITE32.matcher(line);
                if (write.matches()) known.put(write.group(2),write.group(1));
                continue;
            }
            Matcher read=READ32.matcher(line);
            if (!read.matches()) continue;
            String earlier=known.putIfAbsent(read.group(2),read.group(1));
            if (earlier!=null && aliases!=null && !earlier.equals(read.group(1)))
                aliases.put(read.group(1),earlier);
        }
        return known;
    }

    private void forwardLoads(Map<String,BasicBlock> blocks, Map<String,String> aliases) {
        Map<String,Map<String,String>> exit=new LinkedHashMap<>();
        for (BasicBlock b:blocks.values()) {
            Map<String,String> start=b.predecessors.size()==1
                    ? exit.getOrDefault(b.predecessors.get(0).name,Map.of()) : Map.of();
            exit.put(b.name,knownMemory(b,start,aliases));
        }
    }

    private void factorBranchPrefix(Map<String,BasicBlock> blocks, BasicBlock parent, BasicBlock yes, BasicBlock no) {
        if (yes.predecessors.size()!=1 || no.predecessors.size()!=1) return;
        Map<String,String> rename=new LinkedHashMap<>();
        while (yes.lines.size()>1 && no.lines.size()>1) {
            String a=yes.lines.get(0), b=no.lines.get(0);
            int i=a.indexOf(" = "), j=b.indexOf(" = ");
            if (i<0 || j<0) break;
            String rhs=a.substring(i+3);
            if (!reusable(rhs) && !rhs.startsWith("load i32, ptr ")) break;
            if (!rhs.equals(renameValues(b.substring(j+3),rename))) break;
            rename.put(b.substring(0,j),a.substring(0,i));
            parent.lines.add(parent.lines.size()-1,yes.lines.remove(0));
            no.lines.remove(0);
        }
        if (rename.isEmpty()) return;
        for (BasicBlock block:blocks.values())
            block.lines.replaceAll(line->renameValues(line,rename));
    }

    private int storeSuffix(BasicBlock b) {
        int n=b.lines.size()-1;
        while (n>0 && WRITE32.matcher(b.lines.get(n-1)).matches()) n--;
        return b.lines.size()-1-n;
    }

    private String scratch;
    private final Set<String> discardSlots=new HashSet<>();
    private final Set<String> initializedCells=new HashSet<>();
    private final Set<String> padOnly=new HashSet<>();

    private Set<String> pendingProjections;

    private void sinkStores(BasicBlock block) {
        List<String> stores=new ArrayList<>(), other=new ArrayList<>();
        for (String line:block.lines.subList(0,block.lines.size()-1)) {
            if (WRITE32.matcher(line).matches()) {stores.add(line);continue;}
            int eq=line.indexOf(" = ");
            if (!stores.isEmpty() && (eq<0 || !safeArithmetic(line.substring(eq+3)))) return;
            other.add(line);
        }
        if (stores.isEmpty()) return;
        other.addAll(stores);
        other.add(terminator(block));
        block.lines=other;
    }

    private boolean coalesceReads(BasicBlock parent, BasicBlock yes, BasicBlock no, String cond, String target) {
        List<String> lines=new ArrayList<>(), addresses=new ArrayList<>(), values=new ArrayList<>();
        for (BasicBlock branch:List.of(yes,no)) {
            String loaded=null;
            for (String line:branch.lines.subList(0,branch.lines.size()-2)) {
                Matcher read=READ32.matcher(line);
                if (read.matches()) {
                    if (loaded!=null) return false;
                    loaded=read.group(1);
                    values.add(loaded);
                    addresses.add(read.group(2));
                    continue;
                }
                int eq=line.indexOf(" = ");
                if (eq<0 || !safeArithmetic(line.substring(eq+3))) return false;
                if (loaded!=null) {
                    Matcher use=REGISTER.matcher(line);
                    while (use.find()) if (use.group().equals(loaded)) return false;
                }
                lines.add(line);
            }
            Matcher write=WRITE32.matcher(branch.lines.get(branch.lines.size()-2));
            if (loaded==null || !write.matches() || !write.group(1).equals(loaded)) return false;
        }
        String at=appendInstruction(lines,"select i1 "+cond+", ptr "+addresses.get(0)+", ptr "+addresses.get(1));
        lines.add(values.get(0)+" = load i32, ptr "+at);
        lines.add(values.get(1)+" = add i32 "+values.get(0)+", 0");
        lines.add("store i32 "+values.get(0)+", ptr "+target);
        parent.lines.addAll(parent.lines.size()-1,lines);
        yes.lines.subList(0,yes.lines.size()-1).clear();
        no.lines.subList(0,no.lines.size()-1).clear();
        return true;
    }

    private boolean mergeReadUpdate(Map<String,BasicBlock> blocks,BasicBlock parent,BasicBlock yes,BasicBlock no,
                                    String cond) {
        boolean left=no.lines.size()==1;
        BasicBlock active=left?yes:no, idle=left?no:yes;
        if (idle.lines.size()!=1 || active.lines.size()<3 || active.lines.size()>9
                || active.predecessors.size()!=1 || idle.predecessors.size()!=1
                || !terminator(idle).startsWith("br label %") || !terminator(active).equals(terminator(idle))) return false;
        Matcher write=WRITE32.matcher(active.lines.get(active.lines.size()-2));
        if (!write.matches()) return false;
        BasicBlock join=blocks.get(terminator(idle).substring(10));
        if (join==parent || join==active || join==idle || join.predecessors.size()!=2) return false;
        String p=write.group(2), old=null, address=null;
        List<String> code=new ArrayList<>(active.lines.subList(0,active.lines.size()-2));
        for (String line:code) {
            Matcher read=READ32.matcher(line);
            if (read.matches() && read.group(2).equals(p) && old==null) {old=read.group(1);continue;}
            int eq=line.indexOf(" = ");
            if (eq<0 || !safeArithmetic(line.substring(eq+3))) return false;
            if (line.startsWith(p+" = getelementptr ")) address=line.substring(eq+3);
        }
        if (old==null) return false;
        String equivalent=null;
        for (int j=0;j<join.lines.size();j++) {
            String line=join.lines.get(j);
            Matcher later=READ32.matcher(line);
            if (later.matches() && (later.group(2).equals(p) || later.group(2).equals(equivalent))) {
                String chosen=appendInstruction(code,"select i1 "+cond+", i32 "
                        +(left?write.group(1):old)+", i32 "+(left?old:write.group(1)));
                code.add("store i32 "+chosen+", ptr "+p);
                join.lines.set(j,later.group(1)+" = add i32 "+chosen+", 0");
                parent.lines.addAll(parent.lines.size()-1,code);
                active.lines.subList(0,active.lines.size()-1).clear();
                return true;
            }
            int eq=line.indexOf(" = ");
            if (eq<0 || !safeArithmetic(line.substring(eq+3))) return false;
            if (line.substring(eq+3).equals(address)) equivalent=line.substring(0,eq);
        }
        return false;
    }

    private boolean frequentUpdate(BasicBlock parent,String flag,boolean activeTrue,BasicBlock active) {
        for (String s:parent.lines) if (s.startsWith(flag+" = icmp ")) {
            Matcher cmp=COMPARE.matcher(s.substring(flag.length()+3));
            if (!cmp.matches() || !cmp.group(1).startsWith("s")) return false;
            boolean left=constant(cmp.group(3))!=null;
            Integer c=constant(cmp.group(left?3:2));
            if (c==null) return false;
            String rem=cmp.group(left?2:3);

            boolean nonnegative=cmp.group(1).equals(left?"sge":"sle");
            boolean negative=cmp.group(1).equals(left?"slt":"sgt");
            if (c==0 && (activeTrue?nonnegative:negative)) {
                for (String a:active.lines) {
                    int cut=a.indexOf(" = getelementptr ");
                    if (cut<1) continue;
                    Matcher array=ARRAY_GEP.matcher(a.substring(cut+3));
                    if (!array.matches() || !rem.equals(array.group(3))) continue;
                    Integer size=constant(array.group(1).substring(1,array.group(1).indexOf(' ')));
                    for (String line:parent.lines) if (line.startsWith(rem+" = sub i32 ")) {
                        Integer shift=constant(line.substring(line.lastIndexOf(", ")+2));
                        if (shift==null || size==null || shift<=0) continue;
                        boolean divide=active.lines.stream().anyMatch(t->t.contains(" = srem ") || t.contains(" = sdiv "));
                        return shift*(divide?3L:2L)<=size;
                    }
                }
            }
            for (String line:parent.lines) if (line.startsWith(rem+" = srem i32 ")) {
                Integer m=constant(line.substring(line.lastIndexOf(", ")+2));
                if (m==null || m<=0) return false;
                boolean less=cmp.group(1).startsWith("sl")==left;
                int ties=cmp.group(1).endsWith("e")?1:0;
                long accepted=less?(long)c+ties:(long)m-1-c+ties;
                if (!activeTrue) accepted=m-accepted;

                boolean costly=active.lines.stream().anyMatch(t->t.contains(" = srem ") || t.contains(" = sdiv "));
                return costly?4*accepted>=3L*m:8*accepted>=3L*m;
            }
        }
        return false;
    }

    private boolean conditionalUpdate(BasicBlock entry,BasicBlock parent,BasicBlock active,
                                      BasicBlock idle,String cond,boolean yes) {
        if (active.lines.size()<4 || active.lines.size()>7 || idle.lines.size()>3 || !speculatable(idle))
            return false;
        boolean requireProjection=!frequentUpdate(parent,cond,yes,active);
        if (requireProjection && (pendingProjections==null
                || parent.lines.stream().noneMatch(line->line.contains(" = srem i32 "))
                || parent.lines.stream().noneMatch(line->line.contains(" = load i32, ptr "))
                || active.lines.stream().filter(line->READ32.matcher(line).matches()).count()!=1
                || active.lines.stream().anyMatch(line->line.contains(" = srem ") || line.contains(" = sdiv "))))
            return false;
        Matcher store=WRITE32.matcher(active.lines.get(active.lines.size()-2));
        if (!store.matches()) return false;
        String ptr=store.group(2);
        if (ptr.equals("undef") || store.group(1).equals("undef")) return false;
        List<String> code=new ArrayList<>();
        String address=null, cell=null;
        for (String line:active.lines.subList(0,active.lines.size()-2)) {
            Matcher read=READ32.matcher(line);
            if (read.matches()) {
                if (address!=null || !read.group(2).equals(ptr)) return false;
                cell=optimizedName();
                address=appendInstruction(code,"select i1 "+cond+", ptr "+(yes?ptr:cell)+", ptr "+(yes?cell:ptr));
                code.add(read.group(1)+" = load i32, ptr "+address);
            } else {
                int eq=line.indexOf(" = ");
                if (eq<0 || !safeArithmetic(line.substring(eq+3)) || line.contains("undef") || line.contains("poison"))
                    return false;
                code.add(line);
            }
        }
        if (cell==null) return false;
        if (active.lines.stream().anyMatch(t->t.contains(" = srem "))
                && parent.lines.stream().anyMatch(t->t.startsWith(cond+" = icmp ")
                        && (t.endsWith(", 0") || t.contains(" i32 0, ")))) padOnly.add(cell);
        if (requireProjection) pendingProjections.add(cell);
        initializedCells.add(cell);
        entry.lines.add(0,cell+" = alloca i32");
        entry.lines.add(1,"store i32 0, ptr "+cell);
        code.add("store i32 "+store.group(1)+", ptr "+address);
        parent.lines.addAll(parent.lines.size()-1,code);
        active.lines.subList(0,active.lines.size()-1).clear();
        return true;
    }

    private void mergeGuardedWrite(BasicBlock entry,BasicBlock parent,BasicBlock yes,BasicBlock no,String condition) {
        if (yes.predecessors.size()!=1 || no.predecessors.size()!=1 || yes.lines.size()+no.lines.size()>12
                || !terminator(yes).startsWith("br label %") || !terminator(yes).equals(terminator(no))) return;
        if (entry!=null) {sinkStores(yes);sinkStores(no);}
        int t=storeSuffix(yes), f=storeSuffix(no), count=Math.max(t,f);
        if (count==0 || count>3 || (t!=f && Math.min(t,f)>0)) return;
        if (entry!=null && t!=f && count==1
                && conditionalUpdate(entry,parent,t==1?yes:no,t==1?no:yes,condition,t==1)) return;
        String target=null;
        if (entry!=null && t==1 && f==1) {
            Matcher left=WRITE32.matcher(yes.lines.get(yes.lines.size()-2));
            Matcher right=WRITE32.matcher(no.lines.get(no.lines.size()-2));
            if (!left.matches() || !right.matches() || !left.group(2).equals(right.group(2))) return;
            target=left.group(2);
            if (coalesceReads(parent,yes,no,condition,target)) return;
        }
        int predicated=0;
        List<String> merged=new ArrayList<>();
        for (BasicBlock arm:List.of(yes,no)) {
            int n=arm.lines.size()-1-(arm==yes?t:f);
            if ((arm==yes?t:f)==0 && n>0 && (entry==null || n>3)) return;
            for (int i=0;i<n;i++) {
                String line=arm.lines.get(i);
                int eq=line.indexOf(" = ");
                if (eq<0) return;
                String rhs=line.substring(eq+3);
                Matcher read=READ32.matcher(line);
                if (target!=null && read.matches() && ++predicated==1) {

                    String ptr=read.group(2);
                    String selected=appendInstruction(merged,"select i1 "+condition+", ptr "
                            +(arm==yes?ptr:target)+", ptr "+(arm==no?ptr:target));
                    merged.add(read.group(1)+" = load i32, ptr "+selected);
                    continue;
                }
                if (!safeArithmetic(rhs)) return;
                merged.add(line);
            }
        }

        Map<String,String> previousReads=t!=f && parent.predecessors.size()==1
                ?knownMemory(parent.predecessors.get(0),Map.of(),null):Map.of();
        Map<String,String> old=t==f?Map.of():knownMemory(parent,previousReads,null);
        for (int i=0;i<count;i++) {
            Matcher a=WRITE32.matcher(yes.lines.get(yes.lines.size()-1-t+(t==0?0:i)));
            Matcher b=WRITE32.matcher(no.lines.get(no.lines.size()-1-f+(f==0?0:i)));
            boolean left=a.matches(), right=b.matches();
            String ptr=left?a.group(2):b.group(2);
            if (left && right && !ptr.equals(b.group(2))) return;
            String previous=old.get(ptr);
            if (t!=f && (previous==null || previous.equals("undef"))) {

                if (entry==null || count!=1 || !ptr.startsWith("%")) return;
                if (scratch==null) {
                    scratch=optimizedName();
                    discardSlots.add(scratch);
                    entry.lines.add(0,scratch+" = alloca i32");
                }
                String address=appendInstruction(merged,"select i1 "+condition+", ptr "+(left?ptr:scratch)
                        +", ptr "+(right?ptr:scratch));
                merged.add("store i32 "+(left?a.group(1):b.group(1))+", ptr "+address);
                continue;
            }
            String select=appendInstruction(merged,"select i1 "+condition+", i32 "+(left?a.group(1):previous)
                    +", i32 "+(right?b.group(1):previous));
            merged.add("store i32 "+select+", ptr "+ptr);
        }
        parent.lines.addAll(parent.lines.size()-1,merged);
        yes.lines.subList(0,yes.lines.size()-1).clear();
        no.lines.subList(0,no.lines.size()-1).clear();
    }

    private boolean flattenLogic(Map<String,BasicBlock> blocks, BasicBlock from, String cond,
                                 BasicBlock rhs, BasicBlock done, boolean and) {
        if (done.predecessors.size()!=2 || !done.lines.get(0).contains(" = phi i1 ")
                || !terminator(rhs).equals("br label %"+done.name) || !speculatable(rhs)) return false;
        List<String> merged=new ArrayList<>(rhs.lines.subList(0,rhs.lines.size()-1));
        for (String line:done.lines) {
            if (!line.contains(" = phi ")) {merged.add(line);continue;}
            String type=line.contains(" = phi i1 ")?"i1 ":line.contains(" = phi i32 ")?"i32 ":null;
            String left=edgeValue(line,and?rhs.name:from.name), right=edgeValue(line,and?from.name:rhs.name);
            if (type==null || left==null || right==null) return false;
            merged.add(line.substring(0,line.indexOf(" = "))+" = select i1 "+cond+", "+type+left+", "+type+right);
        }
        absorb(blocks,from,done,merged);
        blocks.remove(rhs.name);
        return true;
    }

    private void collapseBranches(Map<String,BasicBlock> blocks,boolean finish) {
        scratch=null;
        ProvenRead witness=new ProvenRead(finish?blocks:null);
        boolean changed;
        do {
            changed = false;
            rebuildPredecessors(blocks);
            for (BasicBlock b : blocks.values()) {
                String branch = terminator(b);
                if (branch.startsWith("br label %")) {
                    BasicBlock child = blocks.get(branch.substring(10));
                    if (child != b && child.predecessors.size() == 1 && !child.lines.get(0).contains(" = phi ")) {
                        absorb(blocks, b, child, child.lines);
                        changed = true;
                        break;
                    }
                    continue;
                }
                Matcher cond = COND.matcher(branch);
                if (!cond.matches()) continue;
                BasicBlock yes = blocks.get(cond.group(2)), no = blocks.get(cond.group(3));
                if (yes!=no && yes!=b && no!=b) {
                    if (flattenLogic(blocks,b,cond.group(1),yes,no,true)
                            || flattenLogic(blocks,b,cond.group(1),no,yes,false)) {
                        changed=true;
                        break;
                    }
                    factorBranchPrefix(blocks,b,yes,no);
                    if (!finish || !mergeReadUpdate(blocks,b,yes,no,cond.group(1)))
                        mergeGuardedWrite(finish?blocks.get("entry"):null,b,yes,no,cond.group(1));
                }
                if (yes == no || yes == b || no == b
                        || yes.lines.size()+no.lines.size()>22) continue;

                if (Math.min(yes.lines.size(),no.lines.size())==1
                        && Math.max(yes.lines.size(),no.lines.size())>7) continue;
                String left = terminator(yes), right = terminator(no);
                List<String> merged=guardedArithmetic(yes,cond.group(1),true,finish,witness);
                if (merged==null) continue;
                List<String> other=guardedArithmetic(no,cond.group(1),false,finish,witness);
                if (other==null) continue;
                merged.addAll(other);
                String select = "select i1 " + cond.group(1) + ", i32 ";
                if (left.startsWith("ret i32 ") && right.startsWith("ret i32 ")) {
                    String result = appendInstruction(merged, select+left.substring(8)+", i32 "+right.substring(8));
                    merged.add("ret i32 " + result);
                    b.lines.remove(b.lines.size()-1);
                    b.lines.addAll(merged);
                } else if (left.startsWith("br label %") && left.equals(right)) {
                    BasicBlock join = blocks.get(left.substring(10));
                    if (join == b || join.predecessors.size()!=2) continue;
                    boolean valid = true;
                    for (String line : join.lines) {
                        if (!line.contains(" = phi ")) { merged.add(line); continue; }
                        if (!line.contains(" = phi i32 ")) { valid=false; break; }
                        String a = edgeValue(line,yes.name), c = edgeValue(line,no.name);
                        if (a==null || c==null) { valid=false; break; }
                        merged.add(line.substring(0,line.indexOf(" = "))+ " = " +select+a+", i32 "+c);
                    }
                    if (!valid) continue;
                    absorb(blocks, b, join, merged);
                } else continue;
                blocks.remove(yes.name);
                blocks.remove(no.name);
                changed = true;
                break;
            }
        } while (changed);
    }

    private String optimizeFunction(List<String> body, boolean finish) {
        return optimizeFunction(body,finish,finish);
    }

    private String optimizeFunction(List<String> body, boolean finish, boolean tryProjection) {
        int checkpoint=nextOptimized;
        pendingProjections=tryProjection?new HashSet<>():null;
        discardSlots.clear();
        initializedCells.clear();
        padOnly.clear();
        Map<String, BasicBlock> blocks = new LinkedHashMap<>();
        Set<String> slots = new LinkedHashSet<>();
        Map<String, String> aliases = new LinkedHashMap<>();
        BasicBlock current = null;
        nextPhi = 0;
        for (String line : body) {
            if (line.endsWith(":")) {
                current = new BasicBlock(line.substring(0, line.length() - 1));
                blocks.put(current.name, current);
            } else {
                current.lines.add(line);
                Matcher slot = SLOT.matcher(line);
                if (slot.matches()) slots.add(slot.group(1));
            }
        }
        for (BasicBlock block : blocks.values()) {
            Matcher target = TARGET.matcher(block.lines.get(block.lines.size() - 1));
            while (target.find()) {
                BasicBlock successor = blocks.get(target.group(1));
                if (!successor.predecessors.contains(block)) successor.predecessors.add(block);
            }
            for (String line : block.lines) {
                Matcher store = STORE.matcher(line);
                if (store.matches() && slots.contains(store.group(2)))
                    block.finalValues.put(store.group(2), store.group(1));
            }
        }
        for (BasicBlock block : blocks.values()) {
            Map<String, String> values = new LinkedHashMap<>();
            List<String> kept = new ArrayList<>();
            for (String line : block.lines) {
                if (SLOT.matcher(line).matches()) continue;
                Matcher store = STORE.matcher(line);
                if (store.matches() && slots.contains(store.group(2))) {
                    values.put(store.group(2), store.group(1));
                    continue;
                }
                Matcher load = LOAD.matcher(line);
                if (load.matches() && slots.contains(load.group(2))) {
                    String slot = load.group(2);
                    String value = values.containsKey(slot) ? values.get(slot) : entryValue(block, slot);
                    aliases.put(load.group(1), value);
                    continue;
                }
                kept.add(line);
            }
            block.lines = kept;
        }
        for (BasicBlock block : blocks.values()) {
            List<String> lines = new ArrayList<>();
            for (Phi phi : block.phis) lines.add(phi.render());
            lines.addAll(block.lines);
            block.lines = lines;
        }
        simplify(blocks.values(), aliases);
        cleanControlFlow(blocks);
        simplify(blocks.values(), aliases);
        expandPowers(blocks.values());
        simplify(blocks.values(), aliases);
        eliminateDead(blocks.values());
        collapseBranches(blocks,finish);
        if (finish) {

            for (int pass=0;pass<3;pass++) {
                int count=aliases.size();
                forwardLoads(blocks,aliases);
                if (count==aliases.size()) break;
                simplify(blocks.values(),aliases);
                eliminateDead(blocks.values());
                collapseBranches(blocks,true);
            }
        }
        simplify(blocks.values(), aliases);
        CycleBuffer periods=new CycleBuffer(this);
        if (!initializedCells.isEmpty()) padUpdates(blocks);
        if (tryProjection && !pendingProjections.isEmpty()) {

            nextOptimized=checkpoint;
            return optimizeFunction(body,finish,false);
        }
        hoistInvariants(blocks,!finish);
        simplify(blocks.values(), aliases);
        Map<String,Span> bounds=new LinkedHashMap<>();
        RecordStorage records=new RecordStorage(this);
        for (String line:blocks.get("entry").lines) {
            Matcher decl=RECORD_ARRAY.matcher(line);
            if (!decl.matches()) continue;
            Type rec=structs.get(decl.group(3));
            if (rec!=null && rec.fields().stream().allMatch(f->f.type()==INT))
                records.declare(decl,rec.fields().size());
        }
        if (finish) {
            Contraction contraction=new Contraction(this,scans);
            rebuildPredecessors(blocks);
            for (BasicBlock head:new ArrayList<>(blocks.values()))
                if (contraction.run(blocks,head)) rebuildPredecessors(blocks);
            conditionalSteps(blocks.values());
            simplify(blocks.values(), aliases);
            eliminateDead(blocks.values());
            normalizeLoopTests(blocks);
            eliminateDead(blocks.values());
            rebuildPredecessors(blocks);
            if (!discardSlots.isEmpty()) {
                for (BasicBlock h:new ArrayList<>(blocks.values())) {
                    if (new PointwiseStore(this,discardSlots).run(blocks,h)) {
                        eliminateDead(blocks.values());
                        rebuildPredecessors(blocks);
                        break;
                    }
                }
            }
            BoundaryPeel boundary=new BoundaryPeel(this);
            boolean peeled=false;
            for (BasicBlock h:new ArrayList<>(blocks.values())) {
                if (blocks.containsKey(h.name) && boundary.run(blocks,h)) {
                    rebuildPredecessors(blocks);
                    peeled=true;
                }
            }
            if (peeled) {
                simplify(blocks.values(),aliases);
                eliminateDead(blocks.values());
            }
            LoopStorage storage=new LoopStorage(this,blocks);
            GuardedEntry guarded=new GuardedEntry(this);
            for (BasicBlock h:new ArrayList<>(blocks.values())) {
                if (h.predecessors.size()!=2 || h.lines.size()<3 || h.lines.size()>8) continue;
                Matcher br=COND.matcher(terminator(h));
                if (!br.matches()) continue;
                BasicBlock p=h.predecessors.get(h.predecessors.get(0).name.equals(br.group(2))?1:0);
                String first=firstSuccessor(h,p);
                if (storage.promote(blocks,h,first)) rebuildPredecessors(blocks);
                if (first==null && guarded.move(blocks,h,p)) rebuildPredecessors(blocks);
            }
            Map<String,Span> indices=countedRanges(blocks);
            boundArrayLoads(blocks,indices);
            records.analyze(blocks,privateLoads,indices);
            matrices.ranges(blocks,privateLoads,indices);
            bounds.putAll(privateLoads);
            simplifyComparisons(blocks,aliases,bounds);
            rebuildPredecessors(blocks);
            exitRanges(blocks,bounds);
            QuotientRuns quotients=new QuotientRuns(this);
            for (BasicBlock h:blocks.values()) quotients.run(blocks,h);
            for (BasicBlock h:new ArrayList<>(blocks.values()))
                if (blocks.containsKey(h.name) && cache.outline(blocks,h)) rebuildPredecessors(blocks);
            StableRead stable=new StableRead(this,blocks);
            for (BasicBlock h:new ArrayList<>(blocks.values()))
                if (stable.run(h)) rebuildPredecessors(blocks);
            FeedbackLoop feedback=new FeedbackLoop(this);
            for (BasicBlock h:new ArrayList<>(blocks.values()))
                if (feedback.run(blocks,h)) rebuildPredecessors(blocks);
            PeriodicRuns runs=new PeriodicRuns(this);
            for (BasicBlock h:new ArrayList<>(blocks.values()))
                if (runs.run(blocks,h)) rebuildPredecessors(blocks);
            for (BasicBlock h:new ArrayList<>(blocks.values()))
                if (scans.run(blocks,h)) rebuildPredecessors(blocks);

            transformLoops(blocks,bounds,true);
            transformLoops(blocks,bounds,false);
            peelDivisorLoops(blocks);
            cleanControlFlow(blocks);
            simplify(blocks.values(), aliases);
            cleanControlFlow(blocks);
            remainderTests(blocks.values());
            eliminateDead(blocks.values());
            inferBounds(blocks.values(),bounds);
            if (boundPhiChains(blocks.values(),bounds)) inferBounds(blocks.values(),bounds);
            cache.lanes.cost(bounds);
            combineRemainders(blocks.values(),bounds);
            oneCorrection(blocks.values(),bounds);
            refineArithmetic(blocks,bounds);
            periods.estimate(blocks.values());
            lowerConstantDivision(blocks.values(),bounds);
            composeMaskedValues(blocks.values());
            reduceConstantMultiplication(blocks.values());
            simplify(blocks.values(), aliases);
            ConditionalReads reads=new ConditionalReads(this);
            boolean split=false;
            rebuildPredecessors(blocks);
            for (BasicBlock join:new ArrayList<>(blocks.values())) {
                if (blocks.containsKey(join.name) && reads.split(blocks,join)) {
                    rebuildPredecessors(blocks);
                    split=true;
                }
            }
            if (split) {
                eliminateDead(blocks.values());
                simplify(blocks.values(),aliases);
            }
        }
        eliminateCommonExpressions(blocks, aliases);
        if (!finish) forwardLoads(blocks,aliases);
        simplify(blocks.values(), aliases);
        if (finish) {
            MemoryFlow flow=new MemoryFlow(blocks.values());
            flow.across(blocks.values(),aliases);
            flow.forward(blocks.values(),aliases);
            simplify(blocks.values(),aliases);
            new DemandedChoice().run(blocks.values());
        }
        eliminateDead(blocks.values());
        if (finish) {
            rebuildPredecessors(blocks);
            useEdgeConstants(blocks);
            LoopResults repeated=new LoopResults(blocks);
            for (BasicBlock h:new ArrayList<>(blocks.values())) if (blocks.containsKey(h.name) && repeated.reuse(h)) rebuildPredecessors(blocks);
            for (BasicBlock head:new ArrayList<>(blocks.values()))
                if (blocks.containsKey(head.name) && (scans.sentinel.run(blocks,head,compact,bounds)
                        || scans.sentinel.pair(blocks,head,compact,bounds)
                        || scans.sentinel.singleBackedge(blocks,head,compact,bounds))) rebuildPredecessors(blocks);
            for (BasicBlock head:new ArrayList<>(blocks.values()))
                if (blocks.containsKey(head.name) && foldGuardedStore(blocks,head)) rebuildPredecessors(blocks);
            rotateLoops(blocks);
            simplify(blocks.values(),aliases);
            cleanControlFlow(blocks);
            eliminateDead(blocks.values());
            fusePhiEdges(blocks);
            rebuildPredecessors(blocks);
            specializeEntry(blocks);
            threadStops(blocks);
            if (blocks.values().stream().anyMatch(h->h.predecessors.size()>=3 && h.lines.size()>=4 && h.lines.size()<=7)) {
                GuardedTrace traces=new GuardedTrace(this,scans.sentinel);
                Map<String,Set<String>> dom=dominators(blocks);
                for (BasicBlock head:new ArrayList<>(blocks.values()))
                    if (traces.run(blocks,head,dom.get(head.name))) rebuildPredecessors(blocks);
                eliminateDead(blocks.values());
            }
            if (!discardSlots.isEmpty()) {
                colocateScratch(blocks);
                eliminateDead(blocks.values());
            }
            rebuildPredecessors(blocks);
            TraceLatch traceLatch=new TraceLatch(this);
            int copies=0;
            for (BasicBlock h:new ArrayList<>(blocks.values()))
                if (traceLatch.run(blocks,h)) {
                    rebuildPredecessors(blocks);
                    if (++copies==4) break;
                }
            if (copies!=0) eliminateDead(blocks.values());
            groupLoadedSums(blocks.values());
            if (periods.available()) {
                rebuildPredecessors(blocks);
                if (periods.apply(blocks,dominators(blocks))) rebuildPredecessors(blocks);
            }
            records.shrink(blocks);
            for (BasicBlock block:blocks.values())
                block.lines.replaceAll(line->scalarCalls.reuse(line,bounds));
            insertShortLoops(blocks);
        } else if (records.fold(blocks)) {
            eliminateDead(blocks.values());
            List<String> flat=new ArrayList<>();
            for (BasicBlock b:blocks.values()) {
                flat.add(b.name+":");
                flat.addAll(b.lines);
            }
            return String.join("\n",splitRecordArrays(flat))+"\n";
        }
        StringBuilder output = new StringBuilder();
        for (BasicBlock block : blocks.values()) {
            output.append(block.name).append(":\n");
            for (String line : block.lines) output.append("  ").append(line).append('\n');
        }
        return output.toString();
    }

    private void groupLoadedSums(java.util.Collection<BasicBlock> blocks) {
        Map<String,Integer> uses=new LinkedHashMap<>();
        for (BasicBlock b:blocks) for (String line:b.lines) {
            int at=line.indexOf(" = ");
            Matcher tokens=REGISTER.matcher(at<0?line:line.substring(at+3));
            while (tokens.find()) uses.merge(tokens.group(),1,Integer::sum);
        }
        record Sum(String op,String start,String term) {}
        for (BasicBlock b:blocks) {
            Map<String,Sum> sums=new LinkedHashMap<>();
            Set<String> reads=new HashSet<>();
            for (String line:b.lines) {
                Matcher load=READ32.matcher(line);
                if (load.matches()) reads.add(load.group(1));
                int at=line.indexOf(" = ");
                if (at<0) continue;
                Matcher m=BINARY.matcher(line.substring(at+3));
                if (m.matches() && (m.group(1).equals("add") || m.group(1).equals("sub"))
                        && reads.contains(m.group(3)))
                    sums.put(line.substring(0,at),new Sum(m.group(1),m.group(2),m.group(3)));
            }
            if (sums.size()<3) continue;
            Set<String> skipped=new HashSet<>();
            Map<String,List<String>> replace=new LinkedHashMap<>();
            for (int i=b.lines.size()-1;i>=0;i--) {
                String line=b.lines.get(i);
                int at=line.indexOf(" = ");
                if (at<0) continue;
                String name=line.substring(0,at);
                Sum root=sums.get(name);
                if (root==null || skipped.contains(name)) continue;
                List<String> terms=new ArrayList<>(), interior=new ArrayList<>();
                terms.add(root.term);
                String acc=root.start;
                while (uses.getOrDefault(acc,0)==1 && sums.containsKey(acc)) {
                    Sum next=sums.get(acc);
                    if (!next.op.equals(root.op)) break;
                    interior.add(acc);
                    terms.add(next.term);
                    acc=next.start;
                }
                if (terms.size()<3) continue;
                skipped.addAll(interior);
                List<String> code=new ArrayList<>();
                while (terms.size()>1) {
                    List<String> layer=new ArrayList<>();
                    for (int j=0;j<terms.size();j+=2)
                        layer.add(j+1==terms.size()?terms.get(j):appendInstruction(code,
                                "add i32 "+terms.get(j)+", "+terms.get(j+1)));
                    terms=layer;
                }
                code.add(name+" = "+root.op+" i32 "+acc+", "+terms.get(0));
                replace.put(name,code);
            }
            if (replace.isEmpty()) continue;
            List<String> out=new ArrayList<>();
            for (String s:b.lines) {
                int at=s.indexOf(" = ");
                String key=at<0?"":s.substring(0,at);
                if (replace.containsKey(key)) out.addAll(replace.get(key));
                else if (!skipped.contains(key)) out.add(s);
            }
            b.lines=out;
        }
    }

    private String entryValue(BasicBlock block, String slot) {
        if (block.entryValues.containsKey(slot)) return block.entryValues.get(slot);
        if (block.predecessors.isEmpty()) {
            block.entryValues.put(slot, "undef");
            return "undef";
        }
        Phi phi = new Phi("%p6phi" + nextPhi++);
        block.entryValues.put(slot, phi.name);
        block.phis.add(phi);
        for (BasicBlock predecessor : block.predecessors) {
            String value = predecessor.finalValues.containsKey(slot)
                    ? predecessor.finalValues.get(slot) : entryValue(predecessor, slot);
            phi.inputs.put(predecessor.name, value);
        }
        return phi.name;
    }

    private String canonical(String name, Map<String, String> aliases) {
        Set<String> visited = new HashSet<>();
        while (aliases.containsKey(name) && visited.add(name)) name = aliases.get(name);
        return name;
    }

    private String replaceValues(String text, Map<String, String> aliases) {
        Matcher matcher = REGISTER.matcher(text);
        StringBuilder output = new StringBuilder();
        while (matcher.find()) matcher.appendReplacement(output, Matcher.quoteReplacement(canonical(matcher.group(), aliases)));
        matcher.appendTail(output);
        return output.toString();
    }

    private String trivialPhi(String name, String rhs) {
        Matcher input = INCOMING.matcher(rhs);
        String common = null;
        while (input.find()) {
            String value = input.group(1);
            if (value.equals(name)) continue;
            if (common != null && !common.equals(value)) return null;
            common = value;
        }
        return common == null ? "undef" : common;
    }

    static Integer constant(String value) {
        if (!value.matches("-?[0-9]+")) return null;
        try { return (int) Long.parseLong(value); }
        catch (NumberFormatException exception) { return null; }
    }

    private String fold(String rhs, Map<String, String> booleans) {
        Matcher extend = EXTEND.matcher(rhs);
        if (extend.matches()) {
            if (extend.group(1).equals("true")) return "1";
            if (extend.group(1).equals("false")) return "0";
        }
        Matcher compare = COMPARE.matcher(rhs);
        if (compare.matches()) {
            String op = compare.group(1), a = compare.group(2), b = compare.group(3);
            Integer x = constant(a), y = constant(b);
            if (x != null && y != null) {
                boolean result = switch (op) {
                    case "eq" -> x.intValue() == y.intValue();
                    case "ne" -> x.intValue() != y.intValue();
                    case "slt" -> x < y;
                    case "sle" -> x <= y;
                    case "sgt" -> x > y;
                    default -> x >= y;
                };
                return Boolean.toString(result);
            }
            if (op.equals("ne") && b.equals("0") && booleans.containsKey(a)) return booleans.get(a);
        }
        Matcher binary = BINARY.matcher(rhs);
        if (!binary.matches()) return rhs;
        String op = binary.group(1), a = binary.group(2), b = binary.group(3);
        Integer x = constant(a), y = constant(b);
        if (x != null && y != null) {
            if ((op.equals("sdiv") || op.equals("srem")) && (y == 0 || (x == Integer.MIN_VALUE && y == -1))) return rhs;
            if (op.equals("shl") && (y < 0 || y >= 32)) return rhs;
            int result = switch (op) {
                case "add" -> x + y;
                case "sub" -> x - y;
                case "mul" -> x * y;
                case "sdiv" -> x / y;
                case "srem" -> x % y;
                default -> x << y;
            };
            return Integer.toString(result);
        }
        if (op.equals("add")) {
            if (a.equals("0")) return b;
            if (b.equals("0")) return a;
        }
        if (op.equals("sub") && b.equals("0")) return a;
        if (op.equals("sdiv") && b.equals("1")) return a;
        if (op.equals("mul")) {
            if (a.equals("0") || b.equals("0")) return "0";
            if (a.equals("1")) return b;
            if (b.equals("1")) return a;
            if (x != null) { String swap = a; a = b; b = swap; y = x; }
            if (y != null && y > 0 && (y & (y - 1)) == 0)
                return "shl i32 " + a + ", " + Integer.numberOfTrailingZeros(y);
        }
        return rhs;
    }

    private boolean reusable(String rhs) {
        return rhs.startsWith("add ") || rhs.startsWith("sub ") || rhs.startsWith("mul ")
                || rhs.startsWith("sdiv ") || rhs.startsWith("srem ") || rhs.startsWith("shl ")
                || rhs.startsWith("icmp ") || rhs.startsWith("zext ") || rhs.startsWith("getelementptr ")
                || rhs.startsWith("sext ") || rhs.startsWith("trunc ") || rhs.startsWith("ashr ")
                || rhs.startsWith("lshr ") || rhs.startsWith("and ") || rhs.startsWith("xor ")
                || rhs.startsWith("select ");
    }

    private void simplify(java.util.Collection<BasicBlock> blocks, Map<String, String> aliases) {
        boolean changed;
        do {
            changed = false;
            Map<String, String> booleans = new LinkedHashMap<>();
            for (BasicBlock block : blocks) for (String line : block.lines) {
                int equals = line.indexOf(" = ");
                if (equals < 0) continue;
                Matcher extend = EXTEND.matcher(replaceValues(line.substring(equals + 3), aliases));
                if (extend.matches()) booleans.put(line.substring(0, equals), extend.group(1));
            }
            for (BasicBlock block : blocks) {
                Map<String, String> expressions = new LinkedHashMap<>();
                Map<String, String> memory = new LinkedHashMap<>();
                List<String> kept = new ArrayList<>();
                for (String line : block.lines) {
                    int equals = line.indexOf(" = ");
                    if (equals < 0) {
                        String rewritten = replaceValues(line, aliases);
                        if (rewritten.startsWith("store ")) {
                            memory.clear();
                            Matcher store = Pattern.compile("store (.+) ([^ ,]+), ptr (.+)").matcher(rewritten);
                            if (store.matches()) memory.put(store.group(1) + ", ptr " + store.group(3), store.group(2));
                        }
                        kept.add(rewritten);
                        continue;
                    }
                    String name = line.substring(0, equals);
                    String rhs = replaceValues(line.substring(equals + 3), aliases);
                    String replacement = rhs.startsWith("phi ") ? trivialPhi(name, rhs) : null;
                    if (rhs.startsWith("call ") && !scalarCalls.accepts(rhs)) {
                        if (scalarCalls.readOnly(rhs)) replacement=memory.putIfAbsent(rhs,name);
                        else memory.clear();
                    }
                    if (rhs.startsWith("load ")) replacement = memory.putIfAbsent(rhs.substring(5), name);
                    if (replacement == null) {
                        rhs = fold(rhs, booleans);
                        if (!rhs.contains(" ")) replacement = rhs;
                        else if (reusable(rhs) || scalarCalls.accepts(rhs)) replacement = expressions.putIfAbsent(rhs, name);
                    }
                    if (replacement != null && !replacement.equals(name)) aliases.put(name, replacement);
                    else kept.add(name + " = " + rhs);
                }
                if (!kept.equals(block.lines)) changed = true;
                block.lines = kept;
            }
        } while (changed);
    }

    private static final Pattern QUICK_SIG=Pattern.compile("define i32 @(\\w+)\\(((?:(?:i32|ptr) %arg\\d+, )*(?:i32|ptr) %arg\\d+)\\) \\{");
    private static final Pattern QUICK_CALL=Pattern.compile("(%\\w+) = call i32 @(\\w+)\\((.+)\\)");
    private record InnerLoop(int arity,int slot,String state,String next,List<String> code,String test,
                             boolean again,String answer,boolean writes) {}
    private final Map<String,InnerLoop> shortCalls=new LinkedHashMap<>();

    private void registerShortLoop(String header,String text) {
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

    private void insertShortLoops(Map<String,BasicBlock> blocks) {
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
                String key=Integer.toString(nextOptimized++);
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
                names.put(f.state,first?seed:optimizedName());
                for (String line:f.code) {
                    int at=line.indexOf(" = ");
                    if (at>0) names.put(line.substring(0,at),optimizedName());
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
                    String r=appendInstruction(more.lines,"call i32 @"+call.group(2)+"("+String.join(", ",args)+")");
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

    private record InlineFunction(List<String> parameters, List<String> lines, String result) {}

    String optimizedName() { return "%p6opt" + nextOptimized++; }

    String appendInstruction(List<String> lines, String rhs) {
        String name = optimizedName();
        lines.add(name + " = " + rhs);
        return name;
    }

    private void registerInline(String header, String body, Map<String, InlineFunction> candidates) {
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

    private List<String> inlineCalls(String body, Map<String, InlineFunction> candidates) {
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
                names.put(instruction.substring(0, instruction.indexOf(" = ")), optimizedName());
            for (String instruction : function.lines()) result.add(renameValues(instruction, names));
            aliases.put(call.group(1), renameValues(function.result(), names));
            budget -= function.lines().size();
        }
        List<String> rewritten = new ArrayList<>();
        for (String line : result) rewritten.add(replaceValues(line, aliases));
        return rewritten;
    }

    private List<String> successors(BasicBlock block) {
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

    private void rebuildPredecessors(Map<String, BasicBlock> blocks) {
        for (BasicBlock block : blocks.values()) block.predecessors.clear();
        for (BasicBlock block : blocks.values()) for (String name : successors(block))
            blocks.get(name).predecessors.add(block);
    }

    private void threadStops(Map<String,BasicBlock> blocks) {
        int budget=128;
        for (BasicBlock head:new ArrayList<>(blocks.values())) {
            if (head.lines.size()<3 || head.lines.size()>12) continue;
            Matcher test=COND.matcher(terminator(head));
            String phi=head.lines.get(0);
            if (!phi.contains(" = phi i32 ") || !test.matches()) continue;
            String state=phi.substring(0,phi.indexOf(" = "));
            for (BasicBlock before:head.predecessors) {
                if (before==head || before.predecessors.size()!=1 || before.lines.size()<3
                        || !terminator(before).equals("br label %"+head.name)) continue;
                BasicBlock outer=before.predecessors.get(0);
                if (outer==head || outer==before) continue;
                String start=edgeValue(phi,before.name);
                String line=before.lines.get(before.lines.size()-2);
                if (start==null || !line.startsWith(start+" = select i1 ")) continue;
                Matcher pick=CHOICE.matcher(line.substring(start.length()+3));
                if (!pick.matches()) continue;
                boolean yes=constant(pick.group(2))!=null;
                String value=pick.group(yes?2:3),other=pick.group(yes?3:2);
                if (constant(value)==null || constant(other)!=null) continue;
                Map<String,String> values=new LinkedHashMap<>();
                values.put(state,value);

                for (int i=1;i<head.lines.size()-1;i++) {
                    String expr=head.lines.get(i);
                    int at=expr.indexOf(" = ");
                    if (at<1) { values.clear();break; }
                    String a=fold(renameValues(expr.substring(at+3),values),Map.of());
                    if (a.contains(" ") || a.startsWith("%")) { values.clear();break; }
                    values.put(expr.substring(0,at),a);
                }
                String flag=values.get(test.group(1));
                if (!"true".equals(flag) && !"false".equals(flag)) continue;
                BasicBlock end=blocks.get(test.group(flag.equals("true")?2:3));
                if (end==outer || end==head || end==before || end.predecessors.size()!=1
                        || end.lines.size()>Math.min(36,budget) || !terminator(end).equals("br label %"+outer.name)
                        || end.lines.stream().anyMatch(x->x.contains("phi ") || x.contains("alloca ")
                                || x.contains("call ") || x.contains("undef") || x.contains("poison"))) continue;
                if (outer.lines.stream().anyMatch(p->p.contains(" = phi ") && edgeValue(p,end.name)==null)) continue;

                if (!dominators(blocks).get(head.name).contains(outer.name)) continue;
                BasicBlock fast=new BasicBlock("p6stop"+nextOptimized++);
                String cond=pick.group(1);
                values.put(cond,Boolean.toString(yes));

                Map<String,String> addresses=new LinkedHashMap<>();
                for (BasicBlock block:blocks.values()) for (String a:block.lines) {
                    int at=a.indexOf(" = getelementptr ");
                    if (at>0 && ARRAY_GEP.matcher(a.substring(at+3)).matches())
                        addresses.put(a.substring(0,at),a.substring(at+3));
                }
                String address=null,stored=null;
                for (int i=before.lines.size()-2;i>=0;i--) {
                    String a=before.lines.get(i);
                    if (a.contains("call ")) break;
                    if (!a.startsWith("store ")) continue;
                    Matcher write=WRITE32.matcher(a);
                    if (write.matches()) {
                        address=addresses.getOrDefault(write.group(2),write.group(2));
                        stored=write.group(1);
                        for (int j=i-1;j>=0;j--) {
                            String prev=before.lines.get(j);
                            if (!prev.startsWith(stored+" = select i1 "+cond+",")) continue;
                            Matcher sel=CHOICE.matcher(prev.substring(stored.length()+3));
                            if (sel.matches()) stored=sel.group(yes?2:3);
                            break;
                        }
                    }
                    break;
                }
                for (int i=0;i<end.lines.size()-1;i++) {
                    String expr=end.lines.get(i);
                    int at=expr.indexOf(" = ");
                    if (at<0) {
                        String write=renameValues(expr,values);
                        Matcher put=WRITE32.matcher(write);

                        if (put.matches() && discardSlots.contains(put.group(2))) continue;
                        address=null;
                        fast.lines.add(write);
                        continue;
                    }
                    String name=expr.substring(0,at);
                    String rhs=renameValues(expr.substring(at+3),values);
                    Matcher select=Pattern.compile("select i1 (true|false), (?:i32|ptr) ([^,]+), (?:i32|ptr) (\\S+)").matcher(rhs);
                    String v=select.matches()?select.group(select.group(1).equals("true")?2:3):fold(rhs,Map.of());
                    if (address!=null && v.startsWith("load i32, ptr ")) {
                        String from=v.substring("load i32, ptr ".length());
                        if (address.equals(addresses.getOrDefault(from,from))) v=stored;
                    }
                    values.put(name,v.contains(" ")?appendInstruction(fast.lines,v):v);
                }
                fast.lines.add(terminator(end));

                for (int k=0;k<outer.lines.size();k++) {
                    String p=outer.lines.get(k);
                    if (!p.contains(" = phi ")) break;
                    String incoming=edgeValue(p,end.name);
                    outer.lines.set(k,p+", [ "+renameValues(incoming,values)+", %"+fast.name+" ]");
                }
                head.lines.set(0,phi.replace("[ "+start+", %"+before.name+" ]","[ "+other+", %"+before.name+" ]"));
                before.lines.set(before.lines.size()-1,"br i1 "+cond+", label %"+(yes?fast:head).name+
                        ", label %"+(yes?head:fast).name);
                Map<String,BasicBlock> ordered=new LinkedHashMap<>();
                for (BasicBlock b:blocks.values()) {
                    ordered.put(b.name,b);
                    if (b==before) ordered.put(fast.name,fast);
                }
                blocks.clear();
                blocks.putAll(ordered);
                budget-=end.lines.size();
                rebuildPredecessors(blocks);
                break;
            }
        }
        if (budget<128) eliminateDead(blocks.values());
    }

    private void specializeEntry(Map<String,BasicBlock> blocks) {
        int budget=112;
        for (BasicBlock head:blocks.values()) {
            if (head.predecessors.size()<2 || head.lines.size()<3 || !COND.matcher(terminator(head)).matches()) continue;
            String phi=head.lines.get(0);
            if (!phi.contains(" = phi i32 ") || head.lines.get(1).contains(" = phi ")) continue;
            String state=phi.substring(0,phi.indexOf(" = "));
            for (BasicBlock before:head.predecessors) {
                if (before==head || !terminator(before).equals("br label %"+head.name)) continue;
                String seed=edgeValue(phi,before.name);
                if (seed==null || constant(seed)==null) continue;
                int snapshot=nextOptimized;
                Map<String,String> values=new LinkedHashMap<>();
                List<String> code=new ArrayList<>();
                Set<String> seen=new HashSet<>();
                values.put(state,seed);
                int decided=0;
                BasicBlock b=head;
                String result=null;
                walk: while (b!=before && seen.size()<6 && seen.add(b.name)) {
                    for (int j=b==head?1:0;j<b.lines.size()-1;j++) {
                        String line=b.lines.get(j);
                        if (line.contains(" = phi ") || line.contains("alloca ") || line.contains("call ")
                                || line.contains("undef") || line.contains("poison")) break walk;
                        int at=line.indexOf(" = ");
                        if (at<0) {
                            if (!line.startsWith("store ")) break walk;
                            code.add(renameValues(line,values));
                            continue;
                        }
                        String rhs=renameValues(line.substring(at+3),values);
                        String simplified=fold(rhs,Map.of());
                        String v=simplified.contains(" ")?appendInstruction(code,simplified):simplified;
                        values.put(line.substring(0,at),v);
                    }
                    if (code.size()>Math.min(budget,40)) break;
                    String end=terminator(b),to;
                    if (end.startsWith("br label %")) to=end.substring(10);
                    else {
                        Matcher test=COND.matcher(end);
                        if (!test.matches()) break;
                        String bit=values.get(test.group(1));
                        if (!"true".equals(bit) && !"false".equals(bit)) break;
                        to=test.group(bit.equals("true")?2:3);
                        decided++;
                    }
                    if (to.equals(head.name)) {
                        String next=edgeValue(phi,b.name);
                        if (next!=null && values.containsKey(next)) result=values.get(next);
                        break;
                    }
                    b=blocks.get(to);
                }
                if (decided<2 || result==null || result.equals(seed) || code.isEmpty()) {
                    nextOptimized=snapshot;
                    continue;
                }
                String finalName=result;
                if (code.stream().noneMatch(t->t.startsWith(finalName+" = select i1 "))) {
                    nextOptimized=snapshot;
                    continue;
                }
                budget-=code.size();
                before.lines.addAll(before.lines.size()-1,code);
                head.lines.set(0,phi.replace("[ "+seed+", %"+before.name+" ]","[ "+result+", %"+before.name+" ]"));
                break;
            }
        }
    }

    private void fusePhiEdges(Map<String,BasicBlock> blocks) {
        rebuildPredecessors(blocks);
        outer: for (BasicBlock b:new ArrayList<>(blocks.values())) {
            if (b.predecessors.size()<2 || b.lines.size()<2 || !terminator(b).startsWith("br label %")) continue;
            BasicBlock to=blocks.get(terminator(b).substring(10));
            if (to==b || !to.lines.get(0).contains(" = phi ")) continue;
            for (BasicBlock p:b.predecessors)
                if (p==to || !terminator(p).equals("br label %"+b.name)) continue outer;
            Map<String,String> phis=new LinkedHashMap<>();
            for (String line:b.lines.subList(0,b.lines.size()-1)) {
                int eq=line.indexOf(" = phi ");
                if (eq<0) continue outer;
                phis.put(line.substring(0,eq),line);
            }
            List<String> replacement=new ArrayList<>();
            for (BasicBlock other:blocks.values()) {
                if (other==b) continue;
                for (String line:other.lines) {
                    String check=line;
                    if (other==to && line.contains(" = phi ")) {
                        String input=edgeValue(line,b.name);
                        if (input==null) continue outer;
                        String original="[ "+input+", %"+b.name+" ]";
                        check=line.replace(original,"");
                        List<String> from=new ArrayList<>();
                        for (BasicBlock p:b.predecessors) {
                            String value=phis.containsKey(input)?edgeValue(phis.get(input),p.name):input;
                            if (value==null || phis.containsKey(value)) continue outer;
                            from.add("[ "+value+", %"+p.name+" ]");
                        }
                        replacement.add(line.replace(original,String.join(", ",from)));
                    }
                    Matcher ref=REGISTER.matcher(check);
                    while (ref.find()) if (phis.containsKey(ref.group())) continue outer;
                }
            }
            for (int j=0;j<replacement.size();j++) to.lines.set(j,replacement.get(j));
            for (BasicBlock p:b.predecessors)
                p.lines.set(p.lines.size()-1,renameValues(terminator(p),Map.of("%"+b.name,"%"+to.name)));
            blocks.remove(b.name);
            rebuildPredecessors(blocks);
        }
    }

    private void cleanControlFlow(Map<String, BasicBlock> blocks) {
        for (BasicBlock block : blocks.values()) {
            int last = block.lines.size() - 1;
            Matcher branch = Pattern.compile("br i1 (true|false), label %([^,]+), label %(.+)").matcher(block.lines.get(last));
            if (branch.matches()) block.lines.set(last, "br label %" + (branch.group(1).equals("true") ? branch.group(2) : branch.group(3)));
        }
        Set<String> reached = new LinkedHashSet<>();
        Deque<String> work = new ArrayDeque<>();
        work.push(blocks.keySet().iterator().next());
        while (!work.isEmpty()) {
            String name = work.pop();
            if (reached.add(name)) for (String next : successors(blocks.get(name))) work.push(next);
        }
        blocks.keySet().retainAll(reached);
        rebuildPredecessors(blocks);
        for (BasicBlock block : blocks.values()) {
            Set<String> predecessors = new HashSet<>();
            for (BasicBlock predecessor : block.predecessors) predecessors.add(predecessor.name);
            for (int i = 0; i < block.lines.size(); i++) {
                String line = block.lines.get(i);
                if (!line.contains(" = phi ")) continue;
                List<String> inputs = new ArrayList<>();
                Matcher input = INCOMING.matcher(line);
                while (input.find()) if (predecessors.contains(input.group(2))) inputs.add(input.group());
                block.lines.set(i, line.substring(0, line.indexOf('[')) + String.join(", ", inputs));
            }
        }
    }

    private Map<String, Set<String>> dominators(Map<String, BasicBlock> blocks) {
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

    private String firstSuccessor(BasicBlock header,BasicBlock entry) {
        Matcher branch=COND.matcher(terminator(header));
        if (!branch.matches()) return null;
        Map<String,String> first=new LinkedHashMap<>();
        for (String line:header.lines) {
            int eq=line.indexOf(" = ");
            if (eq<0) continue;
            String dest=line.substring(0,eq);
            if (line.contains(" = phi i32 ")) {
                String val=edgeValue(line,entry.name);
                if (val!=null) first.put(dest,val);
            } else if (dest.equals(branch.group(1))) {
                String condition=fold(renameValues(line.substring(eq+3),first),Map.of());
                if (condition.equals("true")) return branch.group(2);
                if (condition.equals("false")) return branch.group(3);
            }
        }
        return null;
    }

    private void hoistInvariants(Map<String, BasicBlock> blocks,boolean chooseLayout) {
        rebuildPredecessors(blocks);
        Map<String, Set<String>> domination = dominators(blocks);
        Map<String, Set<String>> loops = new LinkedHashMap<>();
        for (BasicBlock latch : blocks.values()) for (String head : successors(latch)) {
            if (!domination.get(latch.name).contains(head)) continue;
            Set<String> loop = loops.computeIfAbsent(head, key -> new LinkedHashSet<>(List.of(head)));
            Deque<BasicBlock> work = new ArrayDeque<>();
            if (!latch.name.equals(head)) work.push(latch);
            while (!work.isEmpty()) {
                BasicBlock current = work.pop();
                if (loop.add(current.name)) for (BasicBlock predecessor : current.predecessors)
                    if (!predecessor.name.equals(head)) work.push(predecessor);
            }
        }
        if (chooseLayout) matrices.apply(blocks,loops);
        MemoryFlow memory=new MemoryFlow(blocks.values());
        List<String> heads = new ArrayList<>(loops.keySet());
        heads.sort((a, b) -> Integer.compare(loops.get(a).size(), loops.get(b).size()));
        for (String head : heads) {
            Set<String> loop = loops.get(head);
            List<BasicBlock> outside = new ArrayList<>();
            for (BasicBlock predecessor : blocks.get(head).predecessors)
                if (!loop.contains(predecessor.name)) outside.add(predecessor);
            if (outside.size() != 1 || !successors(outside.get(0)).equals(List.of(head))) continue;
            BasicBlock preheader = outside.get(0);
            String entered=firstSuccessor(blocks.get(head),preheader);
            Set<String> writes=new HashSet<>();
            boolean unknownWrite=false;
            Set<String> loopDefinitions = new HashSet<>();
            for (String name : loop) for (String line : blocks.get(name).lines) {
                Matcher store=WRITE32.matcher(line);
                if (store.matches()) writes.add(store.group(2));
                else if (line.startsWith("store ") || (line.contains(" = call ")
                        && !scalarCalls.readOnly(line.substring(line.indexOf(" = ")+3)))) unknownWrite=true;
                int equals = line.indexOf(" = ");
                if (equals >= 0) loopDefinitions.add(line.substring(0, equals));
            }
            boolean changed;
            do {
                changed = false;
                for (String name : loop) {
                    BasicBlock block = blocks.get(name);
                    List<String> kept = new ArrayList<>();
                    for (String line : block.lines) {
                        int equals = line.indexOf(" = ");
                        if (equals < 0) { kept.add(line); continue; }
                        String rhs = line.substring(equals + 3);
                        boolean invariant = safeArithmetic(rhs);
                        if ((name.equals(head) || name.equals(entered)) && scalarCalls.accepts(rhs))
                            invariant=true;
                        if (!unknownWrite && (name.equals(head) || name.equals(entered))) {
                            if (rhs.startsWith("call ") && scalarCalls.stable(rhs,memory,writes)) invariant=true;
                            Matcher load=READ32.matcher(line);
                            if (load.matches())
                                invariant=writes.stream().allMatch(p->memory.separate(p,load.group(2)));
                        }
                        Matcher use = REGISTER.matcher(rhs);
                        while (use.find()) if (loopDefinitions.contains(use.group())) invariant = false;
                        if (invariant) {
                            preheader.lines.add(preheader.lines.size() - 1, line);
                            loopDefinitions.remove(line.substring(0, equals));
                            changed = true;
                        } else kept.add(line);
                    }
                    block.lines = kept;
                }
            } while (changed);
        }
    }

    private String expressionKey(String rhs) {
        Matcher commutative = Pattern.compile("((?:add|mul|and|or|xor|icmp eq|icmp ne) i[0-9]+) ([^,]+), (.+)").matcher(rhs);
        if (commutative.matches() && commutative.group(2).compareTo(commutative.group(3)) > 0)
            return commutative.group(1) + " " + commutative.group(3) + ", " + commutative.group(2);
        return rhs;
    }

    private void eliminateCommonExpressions(Map<String, BasicBlock> blocks, Map<String, String> aliases) {
        rebuildPredecessors(blocks);
        Map<String, Set<String>> domination = dominators(blocks);
        List<BasicBlock> order = new ArrayList<>(blocks.values());
        order.sort((a, b) -> Integer.compare(domination.get(a.name).size(), domination.get(b.name).size()));
        Map<String, Map<String, String>> available = new LinkedHashMap<>();
        for (BasicBlock block : order) {
            String parent = null;
            for (String name : domination.get(block.name)) {
                if (name.equals(block.name)) continue;
                if (parent == null || domination.get(name).size() > domination.get(parent).size()) parent = name;
            }
            Map<String, String> expressions = parent == null ? new LinkedHashMap<>()
                    : new LinkedHashMap<>(available.get(parent));
            List<String> kept = new ArrayList<>();
            for (String line : block.lines) {
                int equals = line.indexOf(" = ");
                if (equals < 0) { kept.add(replaceValues(line, aliases)); continue; }
                String name = line.substring(0, equals);
                String rhs = replaceValues(line.substring(equals + 3), aliases);
                String previous = reusable(rhs) || scalarCalls.accepts(rhs)
                        ? expressions.putIfAbsent(expressionKey(rhs), name) : null;
                if (previous != null) aliases.put(name, canonical(previous, aliases));
                else kept.add(name + " = " + rhs);
            }
            block.lines = kept;
            available.put(block.name, expressions);
        }
    }

    private static final Pattern LOW_MASK=Pattern.compile("and i32 (%\\w+), (\\d+)");

    private void composeMaskedValues(java.util.Collection<BasicBlock> blocks) {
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
                            if (a!=1) term=appendInstruction(out,"mul i32 "+term+", "+a);
                            if (d!=0) term=appendInstruction(out,"add i32 "+term+", "+d);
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

    private void reduceConstantMultiplication(java.util.Collection<BasicBlock> blocks) {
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
                String shifted = appendInstruction(result, "shl i32 " + x + ", " + Long.numberOfTrailingZeros(power));
                result.add(multiplication.group(1) + " = " + (subtract ? "sub" : "add") + " i32 " + shifted + ", " + x);
            }
            block.lines = result;
        }
    }

    private String adjustedReciprocal(List<String> out,String divisor,boolean small) {
        String d=appendInstruction(out,"freeze i32 "+divisor);
        String zero=appendInstruction(out,"icmp eq i32 "+d+", 0");
        String safe=appendInstruction(out,"select i1 "+zero+", i32 1, i32 "+d);
        String fp=small?"float":"double", word=small?"i32":"i64";
        String value=appendInstruction(out,"sitofp i32 "+safe+" to "+fp);
        String inv=appendInstruction(out,"fdiv "+fp+" 1.000000e+00, "+value);
        String bits=appendInstruction(out,"bitcast "+fp+" "+inv+" to "+word);
        String more=appendInstruction(out,"add "+word+" "+bits+", 1");
        return appendInstruction(out,"bitcast "+word+" "+more+" to "+fp);
    }

    private record Reciprocal(String multiplier, String magnitude, String adjustment) {}

    private Reciprocal prepareReciprocal(List<String> out, String divisor) {
        String d=appendInstruction(out,"freeze i32 "+divisor);
        String sign=appendInstruction(out,"ashr i32 "+d+", 31");
        String flipped=appendInstruction(out,"xor i32 "+d+", "+sign);
        String absolute=appendInstruction(out,"sub i32 "+flipped+", "+sign);
        String zero=appendInstruction(out,"icmp eq i32 "+absolute+", 0");
        String safe=appendInstruction(out,"select i1 "+zero+", i32 1, i32 "+absolute);
        String adj=appendInstruction(out,"sub i32 "+safe+", 1");
        String wide=appendInstruction(out,"zext i32 "+safe+" to i64");
        String q=appendInstruction(out,"udiv i64 -1, "+wide);
        String m=appendInstruction(out,"add i64 "+q+", 2");
        return new Reciprocal(m,wide,adj);
    }

    private void directRemainder(List<String> out, String name, String x, Reciprocal reciprocal) {
        String wide=appendInstruction(out,"sext i32 "+x+" to i64");
        String low=appendInstruction(out,"mul i64 "+wide+", "+reciprocal.multiplier);
        String fraction=appendInstruction(out,"zext i64 "+low+" to i128");
        String d=appendInstruction(out,"zext i64 "+reciprocal.magnitude+" to i128");
        String product=appendInstruction(out,"mul i128 "+fraction+", "+d);
        String high=appendInstruction(out,"lshr i128 "+product+", 64");
        String result=appendInstruction(out,"trunc i128 "+high+" to i32");
        String sign=appendInstruction(out,"ashr i32 "+x+", 31");
        String adjust=appendInstruction(out,"and i32 "+sign+", "+reciprocal.adjustment);
        out.add(name+" = sub i32 "+result+", "+adjust);
    }

    private static final Pattern VARIABLE_REM = Pattern.compile("(%\\w+) = srem i32 ([^,]+), (%\\w+)");

    private static final Pattern VARIABLE_QUOTIENT=Pattern.compile("(%\\w+) = sdiv i32 ([^,]+), (%\\w+)");

    private String highMultiplier(List<String> dst,String d) {
        String frozen=appendInstruction(dst,"freeze i32 "+d);
        String zero=appendInstruction(dst,"icmp eq i32 "+frozen+", 0");
        String safe=appendInstruction(dst,"select i1 "+zero+", i32 1, i32 "+frozen);
        String wide=appendInstruction(dst,"sext i32 "+safe+" to i64");
        String sign=appendInstruction(dst,"ashr i64 "+wide+", 63");
        String odd=appendInstruction(dst,"or i64 "+sign+", 1");
        String reciprocal=appendInstruction(dst,"sdiv i64 4611686018427387904, "+wide);
        String next=appendInstruction(dst,"add i64 "+reciprocal+", "+odd);
        return next;
    }

    private String scaledQuotient(List<String> out,String x,String inverse) {
        String a=appendInstruction(out,"sext i32 "+x+" to i128");
        String scale=appendInstruction(out,"sext i64 "+inverse+" to i128");
        String product=appendInstruction(out,"mul i128 "+a+", "+scale);
        String high=appendInstruction(out,"ashr i128 "+product+", 62");
        String sign=appendInstruction(out,"lshr i128 "+product+", 127");
        String q=appendInstruction(out,"trunc i128 "+high+" to i32");
        String adjust=appendInstruction(out,"trunc i128 "+sign+" to i32");
        return appendInstruction(out,"add i32 "+q+", "+adjust);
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
                    int k=inputScale(m,v);
                    if (k!=0) parts.put(dst,new DivPart(a.x,a.d,a.q,k*a.scale));
                }
            } else if (op.equals("add") || op.equals("sub")) {
                DivPart a=parts.get(x),b=parts.get(y);
                if (a!=null && b!=null && (a.q==null)!=(b.q==null) && a.x.equals(b.x) && a.d.equals(b.d)) {
                    int k=op.equals("sub")?-b.scale:b.scale;
                    int quot=a.q!=null?a.scale:k,rem=a.q!=null?k:a.scale;
                    String q=a.q!=null?a.q:b.q;
                    String product=appendInstruction(setup,"mul i32 "+a.d+", "+rem);
                    String coeff=appendInstruction(setup,"sub i32 "+quot+", "+product);
                    String scaled=appendInstruction(out,"mul i32 "+q+", "+coeff);
                    String value=appendInstruction(out,"mul i32 "+a.x+", "+rem);
                    line=dst+" = add i32 "+scaled+", "+value;
                }
            }
            out.add(line);
        }
        body.lines=out;
    }

    private void lowerInvariantDivision(BasicBlock before, BasicBlock head, BasicBlock fast) {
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
                long lo=original.lo, hi=original.hi;
                if ((i==2)==lower) hi=Math.min(hi,split-1);
                else lo=Math.max(lo,split);
                if (lo>hi) continue;
                known.put(input,new Span(lo,hi));
                String value=pick.group(i), definition=expr.getOrDefault(value,"");
                Span range=Span.get(known,value);
                if (definition.startsWith("select i1 ") || BINARY.matcher(definition).matches()) {
                    Span branch=selectedRange(known,expr,definition,depth-1);
                    long left=Math.max(branch.lo,range.lo), right=Math.min(branch.hi,range.hi);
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

    private void boundGlobalArrays(String[] module) {
        globalRanges.clear();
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

    private Map<String,Span> countedRanges(Map<String,BasicBlock> blocks) {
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

    private void boundArrayLoads(Map<String,BasicBlock> blocks,Map<String,Span> indices) {
        privateLoads.clear();
        Map<String,String> arrays=new LinkedHashMap<>();
        for (String line:blocks.get("entry").lines) {
            Matcher decl=LOCAL_ARRAY.matcher(line);
            if (decl.matches()) arrays.put(decl.group(1),decl.group(2));
        }
        if (arrays.isEmpty() && globalRanges.isEmpty()) return;
        arrayRanges(arrays,blocks.values(),false,indices);
    }

    private void proveArraySigns(Set<String> arrays,Map<String,String> owner,
                                 Map<String,String> reads,Map<String,Span> stored,
                                 java.util.Collection<BasicBlock> blocks,Map<String,Span> initial) {
        Map<String,Span> proposed=new LinkedHashMap<>();
        for (String name:arrays) {
            Span s=stored.get(name);
            if (s!=null && s.lo<0 && s.hi>=0 && !s.equals(Span.FULL))
                proposed.put(name,new Span(0,s.hi));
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
                if (value.lo<goal.lo || value.hi>goal.hi) rejected.add(base);
            }
            if (rejected.isEmpty()) {
                stored.putAll(proposed);
                return;
            }
            proposed.keySet().removeAll(rejected);
        }
    }

    private void arrayRanges(Map<String,String> arrays,java.util.Collection<BasicBlock> blocks,boolean module,
                             Map<String,Span> indices) {
        Map<String,String> owner=new LinkedHashMap<>();
        Map<String,Span> values=new LinkedHashMap<>(indices), stored=new LinkedHashMap<>();
        for (BasicBlock b:blocks) for (String line:b.lines) {
            int eq=line.indexOf(" = ");
            if (eq<0) continue;
            String name=line.substring(0,eq), rhs=line.substring(eq+3);
            Matcher gep=ARRAY_GEP.matcher(rhs);
            if (gep.matches() && (gep.group(1).equals(arrays.get(gep.group(2))) ||
                    (!module && globalRanges.containsKey(gep.group(2)))))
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
                if (!span.equals(Span.FULL)) globalRanges.put(base,span);
                compact.consider(base,arrays.get(base),span.lo,span.hi);
            }
            return;
        }
        for (var e:arrays.entrySet()) {
            Span span=stored.get(e.getKey());
            if (span!=null) compact.consider(e.getKey(),e.getValue(),Math.min(span.lo,0),Math.max(span.hi,0));
        }
        reads.forEach((name,base)->{
            if (globalRanges.containsKey(base)) privateLoads.put(name,globalRanges.get(base));
            Span possible=stored.get(base);
            if (arrays.containsKey(base) && possible!=null && !possible.equals(Span.FULL))
                privateLoads.put(name,possible.union(new Span(0,0)));
        });
    }

    private void useEdgeConstants(Map<String,BasicBlock> blocks) {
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

    private void simplifyComparisons(Map<String,BasicBlock> blocks,Map<String,String> aliases,Map<String,Span> facts) {
        if (facts.isEmpty()) return;
        int before=aliases.size();
        for (BasicBlock block:blocks.values()) for (String line:block.lines) {
            int at=line.indexOf(" = icmp ");
            if (at<0) continue;
            Matcher m=COMPARE.matcher(line.substring(at+3));
            if (!m.matches()) continue;
            Span a=Span.get(facts,m.group(2)), b=Span.get(facts,m.group(3));
            String answer=switch(m.group(1)) {
                case "slt" -> a.hi<b.lo?"true":a.lo>=b.hi?"false":null;
                case "sle" -> a.hi<=b.lo?"true":a.lo>b.hi?"false":null;
                case "sgt" -> a.lo>b.hi?"true":a.hi<=b.lo?"false":null;
                case "sge" -> a.lo>=b.hi?"true":a.hi<b.lo?"false":null;
                case "eq","ne" -> {
                    boolean equal=a.lo==a.hi && a.lo==b.lo && a.hi==b.hi;
                    yield equal || a.hi<b.lo || b.hi<a.lo ? Boolean.toString(equal==m.group(1).equals("eq")) : null;
                }
                default -> null;
            };
            if (answer!=null) aliases.put(line.substring(0,at),answer);
        }
        if (aliases.size()==before) return;
        simplify(blocks.values(),aliases);
        cleanControlFlow(blocks);
        simplify(blocks.values(),aliases);
        eliminateDead(blocks.values());
    }

    private static final Pattern LOCAL_ARRAY=Pattern.compile("(%\\w+) = alloca (\\[\\d+ x i32\\])");

    private void exitRanges(Map<String,BasicBlock> blocks,Map<String,Span> result) {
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
                String taken=firstSuccessor(head,pred);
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

    private void inferBounds(java.util.Collection<BasicBlock> blocks, Map<String,Span> known) {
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
                long lo=Math.max(a.lo,b.lo), hi=Math.min(a.hi,b.hi);
                if (lo<=hi && (lo>a.lo || hi<a.hi)) {
                    known.put(name,new Span(lo,hi));
                    changed=true;
                }
            }
            if (!changed) break;
        }
    }

    private boolean boundPhiChains(java.util.Collection<BasicBlock> blocks,Map<String,Span> known) {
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

    private void refineArithmetic(Map<String,BasicBlock> blocks,Map<String,Span> known) {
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
                lo=Math.max(before.lo,lo);
                hi=Math.min(before.hi,hi);
                if (lo<=hi && (lo>before.lo || hi<before.hi)) {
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
                long lo=Math.max(old.lo,value.lo),hi=Math.min(old.hi,value.hi);
                if (lo>hi || (lo==old.lo && hi==old.hi)) continue;
                Span narrowed=new Span(lo,hi);
                local.put(name,narrowed);
                known.put(name,narrowed);
            }
        }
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

    private void remainderTests(java.util.Collection<BasicBlock> blocks) {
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
                    String low=appendInstruction(out,"and i32 "+x+", "+(d-1));
                    out.add(name+" = icmp "+cmp.group(1)+" i32 "+low+", 0");
                    continue;
                }
                int odd=(int)(d>>>t), inv=1;
                for (int j=0;j<5;j++) inv*=2-odd*inv;
                long lo=r>0?0:((long)Integer.MIN_VALUE-r)/d;
                long hi=r<0?0:((long)Integer.MAX_VALUE-r)/d;
                int bias=-r*inv-((int)lo<<t);
                String value=appendInstruction(out,"mul i32 "+x+", "+inv);
                value=appendInstruction(out,"add i32 "+value+", "+bias);
                if (t>0) {
                    String a=appendInstruction(out,"lshr i32 "+value+", "+t);
                    String c=appendInstruction(out,"shl i32 "+value+", "+(32-t));
                    value=appendInstruction(out,"or i32 "+a+", "+c);
                }
                String sense=cmp.group(1).equals("eq")?"ule":"ugt";
                out.add(name+" = icmp "+sense+" i32 "+value+", "+(hi-lo));
            }
            b.lines=out;
        }
    }

    private void oneCorrection(java.util.Collection<BasicBlock> blocks,Map<String,Span> known) {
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
                java.util.Collections.reverse(terms);
                List<String> code=new ArrayList<>();
                String neg=appendInstruction(code,"icmp slt i32 "+x+", 0");
                String shift=appendInstruction(code,"select i1 "+neg+", i32 "+(d-1)+", i32 "+(-d));
                String r=appendInstruction(code,"add i32 "+x+", "+shift);
                String sign=appendInstruction(code,"ashr i32 "+x+", 31");
                List<String> flags=new ArrayList<>();
                for (String t:terms) {
                    r=appendInstruction(code,"add i32 "+r+", "+t);
                    flags.add(appendInstruction(code,"xor i32 "+sign+", "+r));
                }
                String match=reducePairs(code,"and i32",flags);
                String crossed=appendInstruction(code,"icmp sge i32 "+match+", 0");
                String offset=appendInstruction(code,"select i1 "+crossed+", i32 "+sign+", i32 "+shift);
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

    private void combineRemainders(java.util.Collection<BasicBlock> blocks,Map<String,Span> known) {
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
                boolean positive=range.lo>=0;
                if (!positive && range.hi>0) continue;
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
                    if (kind.equals("add") && (positive?other.lo>=0:other.hi<=0))
                        range=Span.of(range.lo+other.lo,range.hi+other.hi);
                    else if (kind.equals("mul") && other.lo>=0) range=range.product(other);
                    else if (kind.equals("shl") && value.equals(a) && other.lo==other.hi && other.lo>=0 && other.lo<32)
                        range=Span.of(range.lo<<other.lo,range.hi<<other.lo);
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
                if (a.lo>=0 && b.lo>=0) {
                    if (op.group(1).equals("add") && a.hi+b.hi<=Integer.MAX_VALUE)
                        return collect(x,factor,expressions,known,depth+1)
                                && collect(y,factor,expressions,known,depth+1);
                    if (op.group(1).equals("mul") && a.hi*b.hi<=Integer.MAX_VALUE) {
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
                String wide=appendInstruction(result,"zext i32 "+entry.getKey()+" to i64");
                String product=appendInstruction(result,"mul i64 "+wide+", "+entry.getValue());
                total=total==null?product:appendInstruction(result,"add i64 "+total+", "+product);
            }
            if (sum.bias!=0) total=appendInstruction(result,"add i64 "+total+", "+sum.bias);
            return total;
        }
        String wide=appendInstruction(result,"zext i32 "+x+" to i64");
        return appendInstruction(result,"mul i64 "+wide+", "+reciprocal);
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
            if (a*input.lo+b<Integer.MIN_VALUE || a*input.hi+b>Integer.MAX_VALUE) break;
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

        if (domain.hi-j>(unit-1-h)/e || j-domain.lo>(unit-1+h)/e) return null;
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
                if (divisor!=null && input.lo>=0 && input.hi<2L*Math.abs((long)divisor)) return false;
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
        String low=appendInstruction(out,"mul i32 "+form.source+", "+slope);
        if (intercept!=0) low=appendInstruction(out,"add i32 "+low+", "+intercept);
        String fraction=appendInstruction(out,"zext i32 "+low+" to i64");
        String scaled=appendInstruction(out,"mul i64 "+fraction+", "+d);
        String high=appendInstruction(out,"lshr i64 "+scaled+", 32");
        if (range.lo>=0) out.add(name+" = trunc i64 "+high+" to i32");
        else {
            String rem=appendInstruction(out,"trunc i64 "+high+" to i32");
            String bias;
            if (form.bias==0 || direct!=null && form.bias>0 && form.bias<form.scale) {
                String sign=appendInstruction(out,"ashr i32 "+form.source+", 31");
                bias=appendInstruction(out,"and i32 "+sign+", "+(1-d));
            } else {
                String sign=appendInstruction(out,"icmp slt i32 "+form.source+", "+(-Math.floorDiv(form.bias,form.scale)));
                bias=appendInstruction(out,"select i1 "+sign+", i32 "+(1-d)+", i32 0");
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
            String v=appendInstruction(code,"add i32 "+first.group(2)+", "+add);
            x=appendInstruction(code,"add i32 "+v+", "+first.group(3));
        } else if (add!=0) x=appendInstruction(code,"add i32 "+x+", "+add);
        String sign=appendInstruction(code,"lshr i32 "+x+", 31");
        String adjusted=appendInstruction(code,"add i32 "+x+", "+sign);
        return appendInstruction(code,"ashr i32 "+adjusted+", 1");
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
        long smallest=low.equals(state)?Math.max(0,a.lo):a.lo;
        long greatest=b.hi;
        long minHigh=Math.max(smallest+gap,high.equals(state)?Math.max(0,b.lo):b.lo);
        long maxLow=Math.min(greatest-gap,a.hi);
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

    private Map<String,Span> conditionalDividends(java.util.Collection<BasicBlock> blocks,Map<String,Span> known) {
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
                if (seed==null || Span.get(known,seed).lo<0 || !defs.getOrDefault(last,"").startsWith("select i1 ")) continue;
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

    private void lowerConstantDivision(java.util.Collection<BasicBlock> blocks, Map<String,Span> known) {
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
                if (x.equals(nonnegative) && range.hi>=0) range=new Span(Math.max(0,range.lo),range.hi);
                boolean remainder=division.group(2).equals("srem");
                if (range.magnitude()<magnitude) {
                    result.add(division.group(1)+" = add i32 "+(remainder?x:"0")+", 0");
                    continue;
                }

                if (range.lo<0 && magnitude>1 && magnitude<=Integer.MAX_VALUE
                        && range.magnitude()<2*magnitude && remainder) {
                    String value=x;
                    if (range.lo<=-magnitude) {
                        String small=appendInstruction(result,"icmp sle i32 "+x+", "+(-magnitude));
                        String plus=appendInstruction(result,"add i32 "+x+", "+magnitude);
                        value=appendInstruction(result,"select i1 "+small+", i32 "+plus+", i32 "+x);
                    }
                    if (range.hi>=magnitude) {
                        String large=appendInstruction(result,"icmp sge i32 "+x+", "+magnitude);
                        String minus=appendInstruction(result,"sub i32 "+x+", "+magnitude);
                        value=appendInstruction(result,"select i1 "+large+", i32 "+minus+", i32 "+value);
                    }
                    result.add(division.group(1)+" = add i32 "+value+", 0");
                    continue;
                }

                if (range.lo>=0 && (magnitude & (magnitude-1))==0 && remainder) {
                    result.add(division.group(1)+" = and i32 "+x+", "+(magnitude-1));
                    continue;
                }
                if (range.lo>=0 && remainder) {
                    String value=x;
                    boolean mersenne=(magnitude & (magnitude+1))==0 && range.hi<=magnitude*magnitude;
                    if (range.hi>=2*magnitude && mersenne) {
                        String low=appendInstruction(result,"and i32 "+x+", "+magnitude);
                        String high=appendInstruction(result,"lshr i32 "+x+", "+Long.numberOfTrailingZeros(magnitude+1));
                        value=appendInstruction(result,"add i32 "+low+", "+high);
                    }
                    if (range.hi<2*magnitude || mersenne) {
                        String large=appendInstruction(result,"icmp uge i32 "+value+", "+magnitude);
                        String reduced=appendInstruction(result,"sub i32 "+value+", "+magnitude);
                        result.add(division.group(1)+" = select i1 "+large+", i32 "+reduced+", i32 "+value);
                        continue;
                    }
                    String occurrence=" = sdiv i32 "+x+", "+division.group(4);
                    if (block.lines.stream().noneMatch(s->s.endsWith(occurrence))) {
                        if (narrowRemainder(result,division.group(1),x,magnitude,range,expressions,known)) continue;
                        long reciprocal=Long.divideUnsigned(-1L,magnitude)+1;
                        String low=fractionalProduct(result,x,reciprocal,expressions,known);
                        String fraction=appendInstruction(result,"zext i64 "+low+" to i128");
                        String prod=appendInstruction(result,"mul i128 "+fraction+", "+magnitude);
                        String high=appendInstruction(result,"lshr i128 "+prod+", 64");
                        result.add(division.group(1)+" = trunc i128 "+high+" to i32");
                        continue;
                    }
                }

                if (mixed && remainder && (magnitude & (magnitude-1))!=0 && range.lo<0
                        && block.lines.stream().noneMatch(s->s.endsWith(" = sdiv i32 "+x+", "+division.group(4)))) {
                    if (narrowRemainder(result,division.group(1),x,magnitude,range,expressions,known)) continue;
                    long reciprocal=Long.divideUnsigned(-1L,magnitude)+1;

                    LinearInput f=linearInput(x,expressions,known);
                    if (f.scale<=1 || f.bias<0 || f.bias>=f.scale) f=new LinearInput(x,1,0);
                    String wide=appendInstruction(result,"sext i32 "+f.source+" to i64");
                    String low=appendInstruction(result,"mul i64 "+wide+", "+(reciprocal*f.scale));
                    if (f.bias!=0) low=appendInstruction(result,"add i64 "+low+", "+(reciprocal*f.bias));
                    String fraction=appendInstruction(result,"zext i64 "+low+" to i128");
                    String prod=appendInstruction(result,"mul i128 "+fraction+", "+magnitude);
                    String high=appendInstruction(result,"lshr i128 "+prod+", 64");
                    String rem=appendInstruction(result,"trunc i128 "+high+" to i32");
                    String sign=appendInstruction(result,"ashr i32 "+f.source+", 31");
                    String bias=appendInstruction(result,"and i32 "+sign+", "+(1-magnitude));
                    result.add(division.group(1)+" = add i32 "+rem+", "+bias);
                    continue;
                }
                if (range.lo<0 && magnitude>1 && (magnitude & (magnitude-1))==0 && remainder) {

                    String negative=appendInstruction(result,"icmp slt i32 "+x+", 0");
                    String inverse=appendInstruction(result,"sub i32 0, "+x);
                    String positive=appendInstruction(result,"and i32 "+x+", "+(magnitude-1));
                    String masked=appendInstruction(result,"and i32 "+inverse+", "+(magnitude-1));
                    String minus=appendInstruction(result,"sub i32 0, "+masked);
                    result.add(division.group(1)+" = select i1 "+negative+", i32 "+minus+", i32 "+positive);
                    continue;
                }
                if (divisor==2 && !remainder && range.lo<0 &&
                        selectHalf(result,division.group(1),x,expressions)) continue;
                String quotient;
                if (magnitude == 1) quotient = x;
                else if (range.lo>=0 && (magnitude & (magnitude-1))==0)
                    quotient=appendInstruction(result,"lshr i32 "+x+", "+Long.numberOfTrailingZeros(magnitude));
                else if ((magnitude & (magnitude - 1)) == 0) {
                    int shift = Long.numberOfTrailingZeros(magnitude);

                    String sign = shift==1 ? null : appendInstruction(result, "ashr i32 " + x + ", 31");
                    String bias = shift==1 ? appendInstruction(result, "lshr i32 "+x+", 31")
                            : appendInstruction(result, "and i32 " + sign + ", " + (magnitude - 1));
                    String adjusted = appendInstruction(result, "add i32 " + x + ", " + bias);
                    quotient = appendInstruction(result, "ashr i32 " + adjusted + ", " + shift);
                } else {

                    int shift = 63-Long.numberOfLeadingZeros(magnitude);
                    long scale=1L<<shift, multiplier=(scale+magnitude-1)/magnitude;
                    while (range.magnitude()*(multiplier*magnitude-scale)>=scale) {
                        shift++;
                        scale<<=1;
                        multiplier=(scale+magnitude-1)/magnitude;
                    }
                    String wide = appendInstruction(result, (range.lo>=0?"zext":"sext")+" i32 " + x + " to i64");
                    String product = appendInstruction(result, "mul i64 " + wide + ", " + multiplier);
                    String shifted = appendInstruction(result, "ashr i64 " + product + ", " + shift);
                    String narrow = appendInstruction(result, "trunc i64 " + shifted + " to i32");
                    if (range.lo>=0) quotient=narrow;
                    else {
                        String sign = appendInstruction(result, "lshr i32 " + x + ", 31");
                        quotient = appendInstruction(result, "add i32 " + narrow + ", " + sign);
                    }
                }
                if (divisor < 0) quotient = appendInstruction(result, "sub i32 0, " + quotient);
                if (division.group(2).equals("sdiv")) result.add(division.group(1) + " = add i32 " + quotient + ", 0");
                else {
                    String product = appendInstruction(result, "mul i32 " + quotient + ", " + divisor);
                    result.add(division.group(1) + " = sub i32 " + x + ", " + product);
                }
            }
            block.lines = result;
        }
    }

    record Loop(BasicBlock before, BasicBlock head, BasicBlock body,
                        Map<String,String> initial, Map<String,String> next, String index, String limit) {
        String start() { return initial.get(index); }
        List<String> instructions() { return body.lines.subList(0,body.lines.size()-1); }
        String condition() { return head.lines.get(head.lines.size()-2).split(" = ",2)[0]; }
    }

    private boolean closeLinearLoop(Map<String,BasicBlock> blocks, Loop l) {
        Map<String,String> expressions = new LinkedHashMap<>();
        for (String line : l.instructions()) {
            int at = line.indexOf(" = ");
            if (at < 0 || !BINARY.matcher(line.substring(at+3)).matches()
                    || line.contains(" = sdiv ") || line.contains(" = srem ")) return false;
            expressions.put(line.substring(0,at),line.substring(at+3));
        }
        List<String> out = new ArrayList<>();
        String run = appendInstruction(out, "icmp slt i32 " + l.start() + ", " + l.limit);
        out.add(l.index + " = select i1 " + run + ", i32 " + l.limit + ", i32 " + l.start());
        String n = appendInstruction(out, "sub i32 " + l.index + ", " + l.start());
        for (String name : l.initial.keySet()) {
            if (name.equals(l.index)) continue;
            Matcher update = BINARY.matcher(expressions.getOrDefault(l.next.get(name),""));
            if (!update.matches()) return false;
            String op = update.group(1), a = update.group(2), b = update.group(3);
            if (op.equals("add") && b.equals(name)) { b=a; a=name; }
            if (!a.equals(name) || !(op.equals("add") || op.equals("sub"))) return false;
            String delta;
            if (b.equals(l.index)) {
                String count = appendInstruction(out,"zext i32 " + n + " to i64");
                String less = appendInstruction(out,"sub i64 " + count + ", 1");
                String pair = appendInstruction(out,"mul i64 " + count + ", " + less);
                String half = appendInstruction(out,"lshr i64 " + pair + ", 1");
                String series = appendInstruction(out,"trunc i64 " + half + " to i32");
                String base = appendInstruction(out,"mul i32 " + n + ", " + l.start());
                delta = appendInstruction(out,"add i32 " + series + ", " + base);
            } else {
                if (expressions.containsKey(b) || l.initial.containsKey(b) || b.equals("undef")) return false;
                delta = appendInstruction(out,"mul i32 " + n + ", " + b);
            }
            out.add(name + " = " + op + " i32 " + l.initial.get(name) + ", " + delta);
        }
        out.add(l.head.lines.get(l.head.lines.size()-2));
        out.add("br label %" + successors(l.head).get(1));
        l.head.lines = out;
        blocks.remove(l.body.name);
        return true;
    }

    private static final String V4 = "<4 x i32>";
    private static final Pattern VEC_BIT = Pattern.compile("(and|or|lshr) i32 ([^,]+), (.+)");
    private static final Pattern VEC_UNSIGNED = Pattern.compile("icmp (ule|ugt) i32 ([^,]+), (.+)");
    static final Pattern ARRAY_GEP = Pattern.compile("getelementptr (\\[\\d+ x i32\\]), ptr ([^,]+), i32 0, i32 (.+)");
    private static final Pattern VECTOR_LOAD = Pattern.compile("load i32, ptr (%\\w+)");
    private static final Pattern VECTOR_STORE = Pattern.compile("store i32 ([^,]+), ptr (%\\w+)");
    private record Distance(long amount, String variable, boolean subtract) {}
    private record Access(String base, Distance offset) {}

    String splat(List<String> lines, String value) {
        if (constant(value)!=null)
            return "<i32 " + String.join(", i32 ",java.util.Collections.nCopies(4,value)) + ">";
        String first = appendInstruction(lines,"insertelement " + V4 + " poison, i32 " + value + ", i32 0");
        return appendInstruction(lines,"shufflevector " + V4 + " " + first + ", " + V4 + " poison, <4 x i32> zeroinitializer");
    }

    static final Pattern CHOICE = Pattern.compile("select i1 (%\\w+), i32 ([^,]+), i32 (.+)");
    private static final Pattern LOGIC = Pattern.compile("select i1 (%\\w+), i1 ([^,]+), i1 (.+)");

    private record Increment(String cond, boolean onTrue, boolean subtract, String step) {}

    private String groupedSteps(String dest,String rhs,Map<String,Set<String>> incoming,
                                Map<String,String> defs,List<String> out) {
        if (!rhs.startsWith("select i1 ") || incoming.values().stream().noneMatch(s->s.contains(dest))) return rhs;
        List<Increment> chain=new ArrayList<>();
        String current=rhs;
        while (true) {
            Matcher choice=CHOICE.matcher(current);
            if (!choice.matches()) return rhs;
            String base=null;
            for (int side=2;side<=3;side++) {
                Matcher op=BINARY.matcher(defs.getOrDefault(choice.group(side),""));
                String source=choice.group(5-side);
                if (!op.matches() || !(op.group(1).equals("add") || op.group(1).equals("sub"))) continue;
                String step=op.group(3);
                if (!op.group(2).equals(source)) {
                    if (!op.group(1).equals("add") || !op.group(3).equals(source)) continue;
                    step=op.group(2);
                }
                base=source;
                chain.add(new Increment(choice.group(1),side==2,op.group(1).equals("sub"),step));
                break;
            }
            if (base==null) return rhs;
            if (incoming.getOrDefault(base,Set.of()).contains(dest)) {
                if (chain.size()<2) return rhs;
                String delta="0";
                for (Increment incr:chain) {
                    String value=appendInstruction(out,"select i1 "+incr.cond+", i32 "
                            +(incr.onTrue?incr.step:"0")+", i32 "+(incr.onTrue?"0":incr.step));
                    delta=appendInstruction(out,(incr.subtract?"sub":"add")+" i32 "+delta+", "+value);
                }
                return "add i32 "+base+", "+delta;
            }
            current=defs.getOrDefault(base,"");
        }
    }

    private void conditionalSteps(java.util.Collection<BasicBlock> blocks) {

        Map<String,Set<String>> incoming=new LinkedHashMap<>();
        for (BasicBlock b:blocks) for (String line:b.lines) {
            if (!line.contains(" = phi i32 ")) break;
            String name=line.substring(0,line.indexOf(" = "));
            Matcher edge=INCOMING.matcher(line);
            while (edge.find()) incoming.computeIfAbsent(name,k->new HashSet<>()).add(edge.group(1));
        }
        for (BasicBlock b:blocks) {
            Map<String,String> defs=new LinkedHashMap<>();
            List<String> out=new ArrayList<>();
            for (String line:b.lines) {
                int eq=line.indexOf(" = ");
                if (eq>=0) {
                    String dest=line.substring(0,eq), rhs=line.substring(eq+3);
                    rhs=groupedSteps(dest,rhs,incoming,defs,out);
                    line=dest+" = "+rhs;
                    Matcher choice=CHOICE.matcher(rhs);
                    if (choice.matches()) {
                        Matcher a=BINARY.matcher(defs.getOrDefault(choice.group(2),""));
                        Matcher c=BINARY.matcher(defs.getOrDefault(choice.group(3),""));
                        if (a.matches() && c.matches() && a.group(1).equals(c.group(1))) {
                            boolean update=(a.group(1).equals("add") || a.group(1).equals("sub"))
                                    && incoming.getOrDefault(a.group(2),Set.of()).contains(dest);
                            if (update && a.group(2).equals(c.group(2))) {
                                String delta=appendInstruction(out,"select i1 "+choice.group(1)
                                        +", i32 "+a.group(3)+", i32 "+c.group(3));
                                rhs=a.group(1)+" i32 "+a.group(2)+", "+delta;
                            }
                            line=dest+" = "+rhs;
                            choice=CHOICE.matcher(rhs);
                        }
                    }
                    if (choice.matches()) {
                        for (int side=2;side<=3;side++) {
                            String update=choice.group(side), base=choice.group(5-side);
                            if (!incoming.getOrDefault(base,Set.of()).contains(dest)) continue;
                            Matcher op=BINARY.matcher(defs.getOrDefault(update,""));
                            if (!op.matches() || !(op.group(1).equals("add") || op.group(1).equals("sub"))) continue;
                            String step=op.group(3);
                            if (!op.group(2).equals(base)) {
                                if (!op.group(1).equals("add") || !step.equals(base)) continue;
                                step=op.group(2);
                            }
                            String delta=appendInstruction(out,"select i1 "+choice.group(1)+", i32 "
                                    +(side==2?step:"0")+", i32 "+(side==3?step:"0"));
                            rhs=op.group(1)+" i32 "+base+", "+delta;
                            line=dest+" = "+rhs;
                            break;
                        }
                    }
                    defs.put(dest,rhs);
                }
                out.add(line);
            }
            b.lines=out;
        }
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

    record Winner(String value,String position,String predicate,boolean last,String candidate) {
        boolean includes(String name) { return name.equals(value) || name.equals(position); }
        String startPosition(Loop l,boolean reverse) {
            if (!last) return l.initial.get(position);
            return Integer.toString(reverse?Integer.MAX_VALUE:Integer.MIN_VALUE);
        }
    }

    Winner indexedExtremum(Loop l,boolean reverse) {
        if (l.initial.size()!=3 || l.initial.containsValue("undef")) return null;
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
        for (String name:l.initial.keySet()) if (!name.equals(l.index)) {
            if (uses.containsKey(l.next.get(name))) return null;
            if (uses.getOrDefault(name,0)==2) value=name;
            if (uses.getOrDefault(name,0)==1) position=name;
        }
        if (value==null || position==null) return null;
        Matcher a=CHOICE.matcher(defs.getOrDefault(l.next.get(value),""));
        Matcher b=CHOICE.matcher(defs.getOrDefault(l.next.get(position),""));
        if (!a.matches() || !b.matches() || !a.group(1).equals(b.group(1)) || uses.get(a.group(1))!=2) return null;
        boolean chooseTrue=a.group(3).equals(value);
        String candidate=a.group(chooseTrue?2:3);
        if (!a.group(chooseTrue?3:2).equals(value) || !b.group(chooseTrue?3:2).equals(position)
                || !b.group(chooseTrue?2:3).equals(l.index)) return null;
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
        String left=a.get(w.value), right=b.get(w.value), lp=a.get(w.position), rp=b.get(w.position);
        String better=appendInstruction(out,"icmp "+w.predicate+" "+V4+" "+left+", "+right);
        String same=appendInstruction(out,"icmp eq "+V4+" "+left+", "+right);
        String first=appendInstruction(out,"icmp "+(reverse!=w.last?"sgt":"slt")+" "+V4+" "+lp+", "+rp);
        String tie=appendInstruction(out,"and <4 x i1> "+same+", "+first);
        String take=appendInstruction(out,"or <4 x i1> "+better+", "+tie);
        a.put(w.value,appendInstruction(out,"select <4 x i1> "+take+", "+V4+" "+left+", "+V4+" "+right));
        a.put(w.position,appendInstruction(out,"select <4 x i1> "+take+", "+V4+" "+lp+", "+V4+" "+rp));
    }

    private void combineWinner(List<String> out,Loop l,Winner w,boolean reverse,
                               Map<String,String> sums,Map<String,String> tail) {
        for (String shuffle:List.of("<i32 2, i32 3, i32 0, i32 1>","<i32 1, i32 0, i32 3, i32 2>")) {
            Map<String,String> pair=new LinkedHashMap<>();
            for (String name:List.of(w.value,w.position))
                pair.put(name,appendInstruction(out,"shufflevector "+V4+" "+sums.get(name)+", "+V4+" poison, "+V4+" "+shuffle));
            joinWinners(out,w,reverse,sums,pair);
        }
        String value=appendInstruction(out,"extractelement "+V4+" "+sums.get(w.value)+", i32 0");
        String position=appendInstruction(out,"extractelement "+V4+" "+sums.get(w.position)+", i32 0");
        if (w.last) {
            String none=appendInstruction(out,"icmp eq i32 "+position+", "+w.startPosition(l,reverse));
            position=appendInstruction(out,"select i1 "+none+", i32 "+l.initial.get(w.position)+", i32 "+position);
        }
        tail.put(w.value,value);
        tail.put(w.position,position);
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

            BasicBlock plan=new BasicBlock(loop.body.name);
            plan.lines.addAll(loop.instructions());
            if (plan.lines.stream().anyMatch(s->s.contains(" = srem i32 "))) remainderTests(List.of(plan));
            instructions=plan.lines;
            local.addAll(loop.initial.keySet());
            local.add(loop.condition());
            offsets.put(loop.index,new Distance(0,null,false));
            Integer first=constant(loop.start()), last=constant(loop.limit);
            if (first!=null && last!=null && last!=Integer.MIN_VALUE && last!=Integer.MAX_VALUE)
                spans.put(loop.index,new Span(Math.min(first,last),Math.max(first,last)));
            for (String line : instructions) {
                int at=line.indexOf(" = ");
                if (at<0) continue;
                String name=line.substring(0,at);
                local.add(name);
                Span stored=privateLoads.get(name);
                spans.put(name,stored!=null?stored:Span.infer(spans,line.substring(at+3)));
                Matcher op=BINARY.matcher(line.substring(at+3));
                if (!op.matches()) continue;
                Integer step=constant(op.group(3));
                if (op.group(2).equals(loop.index) && (op.group(1).equals("add") || op.group(1).equals("sub"))) {
                    boolean sub=op.group(1).equals("sub");
                    if (step!=null) offsets.put(name,new Distance(sub?-step.longValue():step.longValue(),null,false));
                    else if (op.group(3).startsWith("%") && !local.contains(op.group(3)))
                        offsets.put(name,new Distance(0,op.group(3),sub));
                }
            }
        }

        String vector(String operand) {
            if (values.containsKey(operand)) return values.get(operand);
            if (operand.equals(loop.index)) {
                if (vectorOrigin==null) vectorOrigin=splat(lines,origin);
                String v=appendInstruction(lines,"add "+V4+" "+vectorOrigin+", <i32 "+position+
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
                String wide=appendInstruction(setup,"sext i32 "+key.variable+" to i64");
                return key.subtract?appendInstruction(setup,"sub i64 0, "+wide):wide;
            });
        }

        boolean checkOffsets(boolean inclusive) {
            for (Distance d:new LinkedHashSet<>(displacements.keySet())) {
                if (d.variable==null && d.amount==0) continue;
                if (inclusive) {
                    int edge=reverse?Integer.MIN_VALUE:Integer.MAX_VALUE;
                    Integer limit=constant(loop.limit);
                    if (limit==null) guards.add(appendInstruction(setup,"icmp ne i32 "+loop.limit+", "+edge));
                    else if (limit==edge) return false;
                }
                for (boolean lower:List.of(true,false)) {
                    if (d.variable==null && (lower?d.amount>=0:d.amount<=0)) continue;
                    boolean limit=lower==reverse;
                    String endpoint=limit?loop.limit:loop.start();
                    long delta=limit && !inclusive?(lower?1:-1):0;
                    Integer known=constant(endpoint);
                    long extreme=lower?Integer.MIN_VALUE:Integer.MAX_VALUE;
                    if (d.variable==null) {
                        long value=(known==null?extreme:known.longValue())+delta+d.amount;
                        if (lower?value>=extreme:value<=extreme) continue;
                        if (known!=null) return false;
                    }
                    String bound=appendInstruction(setup,"sext i32 "+endpoint+" to i64");
                    String sum=appendInstruction(setup,"add i64 "+bound+", "+offset(d));
                    guards.add(appendInstruction(setup,"icmp "+(lower?"sge":"sle")+" i64 "+sum+", "+(extreme-delta)));
                }
            }
            return true;
        }

        String address(Access a) {
            return pointers.computeIfAbsent(a,key->{
                String start=appendInstruction(setup,"getelementptr i32, ptr "+key.base+", i64 "+offset(key.offset));
                return appendInstruction(setup,"ptrtoint ptr "+start+" to i64");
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

                    String diff=appendInstruction(setup,"sub i64 "+address(w)+", "+address(a));
                    String biased=appendInstruction(setup,"add i64 "+diff+", 15");
                    String apart=appendInstruction(setup,"icmp uge i64 "+biased+", 31");
                    String equal=appendInstruction(setup,"icmp eq i64 "+diff+", 0");
                    guards.add(appendInstruction(setup,"or i1 "+apart+", "+equal));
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
            String product=appendInstruction(lines,"mul "+V4+" "+whole+", "+b);
            return appendInstruction(lines,"sub "+V4+" "+a+", "+product);
        }

        private String vectorQuotient(String a,String b,String y,String ty,boolean small) {
            String u=appendInstruction(lines,"sitofp "+V4+" "+a+" to "+ty);
            String q;
            if (!local.contains(y) && !prepared.containsKey(y) && y.startsWith("%")) {
                String inv=inverseDivisors.computeIfAbsent(ty+y,k->{
                    String c=adjustedReciprocal(setup,y,small);
                    String lane=appendInstruction(setup,"insertelement "+ty+" poison, "+(small?"float ":"double ")+c+", i32 0");
                    return appendInstruction(setup,"shufflevector "+ty+" "+lane+", "+ty+" poison, "+V4+" zeroinitializer");
                });
                q=appendInstruction(lines,"fmul "+ty+" "+u+", "+inv);
            } else {
                String v=appendInstruction(lines,"sitofp "+V4+" "+b+" to "+ty);
                q=appendInstruction(lines,"fdiv "+ty+" "+u+", "+v);
            }
            return appendInstruction(lines,"fptosi "+ty+" "+q+" to "+V4);
        }

        String division(String x, int divisor, boolean rem, boolean nonnegative,Span span) {
            if (rem && divisor<0) divisor=-divisor;
            if (x==null || divisor<=0) return null;
            if (span.magnitude()<divisor) return rem?x:"zeroinitializer";
            if (span.lo>=0) nonnegative=true;
            if (divisor==1) return rem?"zeroinitializer":x;
            String quotient;
            if (rem && span.magnitude()<2L*divisor && (!nonnegative || (divisor & (divisor-1))!=0)) {
                String d=vector(Integer.toString(divisor)), r=x;
                if (!nonnegative && span.lo<=-divisor) {
                    String low=appendInstruction(lines,"icmp slt "+V4+" "+x+", "+vector(Integer.toString(1-divisor)));
                    String mask=appendInstruction(lines,"sext <4 x i1> "+low+" to "+V4);
                    String correction=appendInstruction(lines,"and "+V4+" "+mask+", "+d);
                    r=appendInstruction(lines,"add "+V4+" "+r+", "+correction);
                }
                if (span.hi>=divisor) {
                    String high=appendInstruction(lines,"icmp sgt "+V4+" "+x+", "+vector(Integer.toString(divisor-1)));
                    String mask=appendInstruction(lines,"sext <4 x i1> "+high+" to "+V4);
                    String correction=appendInstruction(lines,"and "+V4+" "+mask+", "+d);
                    r=appendInstruction(lines,"sub "+V4+" "+r+", "+correction);
                }
                return r;
            }
            if ((divisor & (divisor-1))==0) {
                String shift=vector(Integer.toString(Integer.numberOfTrailingZeros(divisor)));
                String mask=vector(Integer.toString(divisor-1));
                if (nonnegative)
                    return appendInstruction(lines,(rem?"and ":"lshr ")+V4+" "+x+", "+(rem?mask:shift));
                String sign=appendInstruction(lines,"ashr "+V4+" "+x+", "+vector("31"));
                String bias=appendInstruction(lines,"and "+V4+" "+sign+", "+mask);
                String biased=appendInstruction(lines,"add "+V4+" "+x+", "+bias);
                if (rem) {
                    String residue=appendInstruction(lines,"and "+V4+" "+biased+", "+mask);
                    return appendInstruction(lines,"sub "+V4+" "+residue+", "+bias);
                }
                return appendInstruction(lines,"ashr "+V4+" "+biased+", "+shift);
            }
            boolean small=span.magnitude()<=(1<<20);
            String scalar=small?"float":"double", type="<4 x "+scalar+">";
            double adjusted=small?(double)Math.nextUp(1.0f/divisor):Math.nextUp(1.0/divisor);
            long bits=Double.doubleToRawLongBits(adjusted);
            String k=scalar+" 0x"+Long.toHexString(bits);
            String reciprocal="<"+String.join(", ",java.util.Collections.nCopies(4,k))+">";
            String wide=appendInstruction(lines,"sitofp "+V4+" "+x+" to "+type);
            String scaled=appendInstruction(lines,"fmul "+type+" "+wide+", "+reciprocal);
            quotient=appendInstruction(lines,"fptosi "+type+" "+scaled+" to "+V4);
            if (!rem) return quotient;
            String prod=constantProduct(quotient,divisor);
            return appendInstruction(lines,"sub "+V4+" "+x+", "+prod);
        }

        String prefixState, prefixRule;
        PrefixGuard activePrefix;

        void boundPrefix() {
            if (prefixState==null || !(prefixRule.equals("sgt") || prefixRule.equals("slt"))) return;
            boolean maximum=prefixRule.equals("sgt"), active=false, benefit=false;
            String update=loop.next.get(prefixState), seed=loop.initial.get(prefixState);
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
                    candidate.put(name,maximum?new Span(term.lo,bound):new Span(-bound,term.hi));
                    active=true;
                } else if (active) {
                    Matcher op=BINARY.matcher(rhs);
                    if (op.matches() && (op.group(1).equals("srem") || op.group(1).equals("sdiv"))
                            && Span.get(spans,op.group(2)).magnitude()>(1<<20)
                            && Span.get(candidate,op.group(2)).magnitude()<=(1<<20)) benefit=true;
                    if (!privateLoads.containsKey(name)) candidate.put(name,Span.infer(candidate,rhs));
                }
            }
            if (!benefit) return;
            Integer initial=constant(seed);
            if (initial==null) guards.add(appendInstruction(setup,"icmp "+(maximum?"sle":"sge")
                    +" i32 "+seed+", "+(maximum?bound:-bound)));
            else if (maximum?initial>bound:initial< -bound) return;
            spans.putAll(candidate);
        }

        private String combinePrefix(String op,String a,String b) {
            if (op.equals("add") || op.equals("sub")) return appendInstruction(lines,op+" "+V4+" "+a+", "+b);
            String take=appendInstruction(lines,"icmp "+op+" "+V4+" "+a+", "+b);
            return appendInstruction(lines,"select <4 x i1> "+take+", "+V4+" "+a+", "+V4+" "+b);
        }

        private String prefixValue(String rhs) {
            String op=prefixRule;
            boolean additive=op.equals("add") || op.equals("sub");
            Matcher update=(additive?BINARY:CHOICE).matcher(rhs);
            if (!update.matches()) return null;
            String term=vector(update.group(update.group(2).equals(prefixState)?3:2));
            if (term==null) return null;
            int position=lines.size();
            String operand=term;
            for (int distance:List.of(1,2)) {
                List<String> shift=new ArrayList<>();
                for (int j=0;j<4;j++) {
                    int k=reverse?j+distance:j-distance;
                    if (k<0 || k>3) k=additive?4:(reverse?3:0);
                    shift.add("i32 "+k);
                }
                String moved=appendInstruction(lines,"shufflevector "+V4+" "+term+", "+V4+
                        " zeroinitializer, "+V4+" <"+String.join(", ",shift)+">");
                term=combinePrefix(additive?"add":op,term,moved);
            }
            String lane=reverse?"zeroinitializer":"<i32 3, i32 3, i32 3, i32 3>";
            String prior=appendInstruction(lines,"shufflevector "+V4+" "+values.get(prefixState)+", "+V4+
                    " poison, "+V4+" "+lane);
            String result=combinePrefix(op,prior,term);
            if (!additive) {
                if (activePrefix==null) activePrefix=new PrefixGuard(IRGenerator.this);
                activePrefix.add(operand,result,lines.subList(position,lines.size()));
            }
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
                return appendInstruction(lines,"mul "+V4+" "+x+", "+vector(Integer.toString(multiplier)));
            String acc=null;
            for (List<Integer> group:List.of(positive,negative)) for (int bit:group) {
                String part=bit==0?x:appendInstruction(lines,"shl "+V4+" "+x+", "+vector(Integer.toString(bit)));
                acc=acc==null?part:appendInstruction(lines,(group==positive?"add ":"sub ")+V4+" "+acc+", "+part);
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
                if (prefixState!=null && loop.next.get(prefixState).equals(dst)) {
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
                        Integer begin=constant(loop.start()), end=constant(loop.limit);
                        if (delta.variable!=null || (reverse && delta.amount!=0)) return false;
                        if (delta.amount<0 && (begin==null || begin+delta.amount<Integer.MIN_VALUE)) return false;
                        if (delta.amount>1 && (end==null || end-1L+delta.amount>Integer.MAX_VALUE)) return false;
                    }
                    addresses.put(dst,new Access(base,delta));
                    String ptr=appendInstruction(lines,"getelementptr " + gep.group(1) + ", ptr " + base + ", i32 0, i32 " + origin);
                    String distance=offset(delta);
                    if (delta.variable!=null)
                        ptr=appendInstruction(lines,"getelementptr i32, ptr "+ptr+", i64 "+distance);
                    if (position+delta.amount!=0)
                        ptr=appendInstruction(lines,"getelementptr i32, ptr "+ptr+", i64 "+(position+delta.amount));
                    values.put(dst,ptr);
                } else if (load.matches() && addresses.containsKey(load.group(1))) {
                    if (lane==0) sequence.add(new MemoryOp(addresses.get(load.group(1)),false));
                    values.put(dst,appendInstruction(lines,"load " + V4 + ", ptr " + values.get(load.group(1)) + ", align 4"));
                } else if (store.matches() && addresses.containsKey(store.group(2))) {
                    String value=vector(store.group(1));
                    if (value==null) return false;
                    stores.add(store.group(2));
                    if (lane==0) sequence.add(new MemoryOp(addresses.get(store.group(2)),true));
                    lines.add("store " + V4 + " " + value + ", ptr " + values.get(store.group(2)) + ", align 4");
                } else if (compare.matches()) {
                    String a=vector(compare.group(2)), b=vector(compare.group(3));
                    if (a==null || b==null) return false;
                    values.put(dst,appendInstruction(lines,"icmp "+compare.group(1)+" "+V4+" "+a+", "+b));
                } else if (choice.matches()) {
                    String c=values.get(choice.group(1)), a=vector(choice.group(2)), b=vector(choice.group(3));
                    if (c==null || a==null || b==null) return false;
                    values.put(dst,appendInstruction(lines,"select <4 x i1> "+c+", "+V4+" "+a+", "+V4+" "+b));
                } else if (logic.matches()) {
                    String c=values.get(logic.group(1)), a=mask(logic.group(2)), b=mask(logic.group(3));
                    if (c==null || a==null || b==null) return false;
                    values.put(dst,appendInstruction(lines,"select <4 x i1> "+c+", <4 x i1> "+a+", <4 x i1> "+b));
                } else if (extend.matches()) {
                    String c=values.get(extend.group(1));
                    if (c==null) return false;
                    values.put(dst,appendInstruction(lines,"zext <4 x i1> "+c+" to "+V4));
                } else if (op.matches() && (op.group(1).equals("srem") || op.group(1).equals("sdiv"))) {
                    Integer d=constant(op.group(3));
                    String v=d==null?varyingDivision(op.group(2),op.group(3),op.group(1).equals("srem"),
                            Span.get(spans,op.group(2))):
                            division(vector(op.group(2)),d,op.group(1).equals("srem"),
                            positiveIndex && loop.index.equals(op.group(2)),Span.get(spans,op.group(2)));
                    if (v==null) return false;
                    values.put(dst,v);
                } else if (op.matches() && !op.group(1).startsWith("sd") && !op.group(1).equals("srem")) {
                    String a=vector(op.group(2)), b=vector(op.group(3));
                    if (a==null || b==null) return false;
                    Integer factor=constant(op.group(3));
                    if (op.group(1).equals("mul") && factor!=null && factor>1)
                        values.put(dst,constantProduct(a,factor));
                    else values.put(dst,appendInstruction(lines,op.group(1)+" "+V4+" "+a+", "+b));
                } else return false;
            }
            for (String name:sums.keySet()) sums.put(name,values.get(loop.next.get(name)));
            return true;
        }
    }

    static final Pattern POINTER_CHOICE=Pattern.compile("(%\\w+) = select i1 (%\\w+), ptr ([^,]+), ptr (\\S+)");

    private void padUpdates(Map<String,BasicBlock> blocks) {
        BasicBlock entry=blocks.get("entry");
        Map<String,Integer> total=new LinkedHashMap<>(), old=new LinkedHashMap<>();
        List<IndexProjection> plans=new ArrayList<>();
        Set<String> moved=new HashSet<>();
        for (BasicBlock b:blocks.values()) {
            Map<String,String> local=new LinkedHashMap<>();
            List<String> output=new ArrayList<>();
            for (String s:b.lines) {
                int at=s.indexOf(" = getelementptr ");
                if (at>0) local.put(s.substring(0,at),s.substring(at+3));
                Matcher choose=POINTER_CHOICE.matcher(s);
                if (choose.matches()) {
                    boolean yes=initializedCells.contains(choose.group(4));
                    String cell=choose.group(yes?4:3);
                    Matcher gep=ARRAY_GEP.matcher(local.getOrDefault(choose.group(yes?3:4),""));
                    if (initializedCells.contains(cell) && !moved.contains(cell) && gep.matches()
                            && entry.lines.contains(gep.group(2)+" = alloca "+gep.group(1))) {
                        String base=gep.group(2);
                        Integer n=constant(gep.group(1).substring(1,gep.group(1).indexOf(' ')));
                        if (n!=null && n>0 && n<Integer.MAX_VALUE-512 && total.getOrDefault(base,n)-n<256) {
                            int slot=total.getOrDefault(base,n);
                            IndexProjection plan=new IndexProjection(this,choose.group(2),gep.group(3),
                                    choose.group(yes?3:4),choose.group(1),yes);
                            String index;
                            if (plan.eligible(blocks,b,base)) {
                            if (pendingProjections!=null) pendingProjections.remove(cell);
                                plans.add(plan);
                                total.put(base,slot+IndexProjection.SLOTS);
                                index=plan.projectedIndex(slot);
                            } else {
                                if (!padOnly.contains(cell)) { output.add(s); continue; }
                                total.put(base,slot+1);
                                index=appendInstruction(output,"select i1 "+choose.group(2)+", i32 "
                                        +(yes?gep.group(3):slot)+", i32 "+(yes?slot:gep.group(3)));
                            }
                            old.put(base,n);
                            moved.add(cell);
                            s=choose.group(1)+" = getelementptr "+gep.group(1)+", ptr "+base+", i32 0, i32 "+index;
                        }
                    }
                }
                output.add(s);
            }
            b.lines=output;
        }
        if (total.isEmpty()) return;
        for (var change:total.entrySet()) {
            String base=change.getKey();
            int n=old.get(base), m=change.getValue();
            String type="["+m+" x i32]";
            int at=entry.lines.indexOf(base+" = alloca ["+n+" x i32]");
            entry.lines.set(at,base+" = alloca "+type);
            for (int i=n;i<m;i++) {
                String cell=optimizedName();
                entry.lines.add(++at,cell+" = getelementptr "+type+", ptr "+base+", i32 0, i32 "+i);
                entry.lines.add(++at,"store i32 0, ptr "+cell);
            }
        }
        for (BasicBlock b:blocks.values()) {
            b.lines.replaceAll(line->{
                int at=line.indexOf(" = getelementptr ");
                if (at<1) return line;
                Matcher gep=ARRAY_GEP.matcher(line.substring(at+3));
                if (!gep.matches() || !total.containsKey(gep.group(2))) return line;
                String base=gep.group(2);
                return line.replace("getelementptr ["+old.get(base)+" x i32]", "getelementptr ["+total.get(base)+" x i32]");
            });
        }
        for (IndexProjection plan:plans) plan.apply(blocks);
        if (!plans.isEmpty()) eliminateDead(blocks.values());

    }

    private void colocateScratch(Map<String,BasicBlock> blocks) {
        BasicBlock entry=blocks.get("entry");
        Map<String,Integer> padding=new LinkedHashMap<>();
        for (BasicBlock block:blocks.values()) {
            Map<String,String> pointers=new LinkedHashMap<>();
            List<String> lines=new ArrayList<>();
            for (String line:block.lines) {
                int at=line.indexOf(" = getelementptr ");
                if (at>=0) pointers.put(line.substring(0,at),line.substring(at+3));
                Matcher pick=POINTER_CHOICE.matcher(line);
                if (pick.matches()) {
                    boolean left=discardSlots.contains(pick.group(4));
                    Matcher gep=ARRAY_GEP.matcher(pointers.getOrDefault(pick.group(left?3:4),""));
                    if (discardSlots.contains(pick.group(left?4:3)) && gep.matches()
                            && entry.lines.contains(gep.group(2)+" = alloca "+gep.group(1))) {
                        Integer n=constant(gep.group(1).substring(1,gep.group(1).indexOf(' ')));
                        if (n!=null && n>0 && n<Integer.MAX_VALUE && gep.group(1).equals("["+n+" x i32]")) {
                            padding.put(gep.group(2),n);
                            String index=appendInstruction(lines,"select i1 "+pick.group(2)+", i32 "
                                    +(left?gep.group(3):n)+", i32 "+(left?n:gep.group(3)));
                            line=pick.group(1)+" = getelementptr ["+(n+1)+" x i32], ptr "+gep.group(2)
                                    +", i32 0, i32 "+index;
                        }
                    }
                }
                lines.add(line);
            }
            block.lines=lines;
        }
        for (var item:padding.entrySet()) {
            String base=item.getKey()+" = alloca [";
            int n=item.getValue();
            int i=entry.lines.indexOf(base+n+" x i32]");
            entry.lines.set(i,base+(n+1)+" x i32]");
        }
    }

    private VectorPack storePlan(Loop l,BasicBlock entry,boolean inclusive,boolean reverse) {
        if (discardSlots.isEmpty()) return new VectorPack(l);
        Map<String,Integer> sizes=new LinkedHashMap<>();
        int capacity=Integer.MAX_VALUE;
        BasicBlock copy=new BasicBlock(l.body.name);
        boolean changed=false;
        for (int j=0;j<l.instructions().size();j++) {
            String line=l.instructions().get(j);
            int eq=line.indexOf(" = ");
            if (eq>=0) {
                Matcher gep=ARRAY_GEP.matcher(line.substring(eq+3));
                if (gep.matches() && gep.group(3).equals(l.index)
                        && (gep.group(2).startsWith("@global.")
                        || entry.lines.contains(gep.group(2)+" = alloca "+gep.group(1)))) {
                    Integer size=constant(gep.group(1).substring(1,gep.group(1).indexOf(' ')));
                    if (size!=null && size>0) sizes.put(line.substring(0,eq),size);
                }
            }
            Matcher pick=POINTER_CHOICE.matcher(line);
            if (pick.matches() && j+1<l.instructions().size()) {
                boolean enabled=discardSlots.contains(pick.group(4));
                String p=pick.group(enabled?3:4);
                Matcher store=WRITE32.matcher(l.instructions().get(j+1));
                if (discardSlots.contains(pick.group(enabled?4:3)) && sizes.containsKey(p)
                        && store.matches() && store.group(2).equals(pick.group(1))) {
                    capacity=Math.min(capacity,sizes.get(p));
                    String old=appendInstruction(copy.lines,"load i32, ptr "+p);
                    String update=store.group(1);
                    String result=appendInstruction(copy.lines,"select i1 "+pick.group(2)+", i32 "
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
        copy.lines.add(terminator(l.body));
        VectorPack plan=new VectorPack(new Loop(l.before,l.head,copy,l.initial,l.next,l.index,l.limit));
        String low=reverse?l.limit:l.start(), high=reverse?l.start():l.limit;
        int min=reverse && !inclusive?-1:0, max=reverse || inclusive?capacity-1:capacity;
        if (constant(low)==null || constant(low)<min)
            plan.guards.add(appendInstruction(plan.setup,"icmp sge i32 "+low+", "+min));
        if (constant(high)==null || constant(high)>max)
            plan.guards.add(appendInstruction(plan.setup,"icmp sle i32 "+high+", "+max));
        return plan;
    }

    private boolean shortReduction(Map<String,BasicBlock> blocks,Loop l,String sum) {
        if (!l.start().equals("0") || l.instructions().size()>10 || !l.limit.startsWith("%")) return false;
        int count=0;
        for (String line:l.before.lines) {
            if (!line.startsWith(l.limit+" = ")) continue;
            Matcher rem=BINARY.matcher(line.substring(l.limit.length()+3));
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
            if (!gep.group(3).equals(l.index)) return false;
            String type=gep.group(1), base=gep.group(2);
            Integer size=constant(type.substring(1,type.indexOf(' ')));
            if (size==null || size<width || (!base.startsWith("@global.")
                    && !blocks.get("entry").lines.contains(base+" = alloca "+type))) return false;
            array=true;
        }
        if (!array) return false;
        Matcher link=COND.matcher(terminator(l.head));
        if (!link.matches() || link.group(3).equals(l.body.name)) return false;
        VectorPack pack=new VectorPack(l);
        String bound=splat(pack.setup,l.limit);
        String total=null;
        for (int j=0;j<width;j+=4) {
            Map<String,String> partial=new LinkedHashMap<>();
            partial.put(sum,"zeroinitializer");
            if (!pack.emitPack("0",j,partial,true) || partial.get(sum)==null) return false;
            String lanes="<i32 "+j+", i32 "+(j+1)+", i32 "+(j+2)+", i32 "+(j+3)+">";
            String valid=appendInstruction(pack.lines,"icmp slt "+V4+" "+lanes+", "+bound);
            String term=appendInstruction(pack.lines,"select <4 x i1> "+valid+", "+V4+" "+partial.get(sum)+", "+V4+" zeroinitializer");
            total=total==null?term:appendInstruction(pack.lines,"add "+V4+" "+total+", "+term);
        }
        String delta=horizontal(pack.lines,"add",total);
        pack.lines.add(sum+" = add i32 "+l.initial.get(sum)+", "+delta);
        String positive=appendInstruction(pack.lines,"icmp sgt i32 "+l.limit+", 0");
        pack.lines.add(l.index+" = select i1 "+positive+", i32 "+l.limit+", i32 0");
        pack.lines.add(l.head.lines.get(l.head.lines.size()-2));
        pack.lines.add("br label %"+link.group(3));
        l.head.lines=new ArrayList<>(pack.setup);
        l.head.lines.addAll(pack.lines);
        blocks.remove(l.body.name);
        return true;
    }

    private boolean vectorizeChain(Map<String,BasicBlock> blocks,Loop l,boolean inclusive,boolean reverse) {
        if (l.initial.size()<2 || l.initial.size()>3 || l.instructions().size()>38) return false;
        Map<String,List<String>> users=new LinkedHashMap<>();
        for (String line:l.instructions()) {
            int eq=line.indexOf(" = ");
            Matcher use=REGISTER.matcher(eq<0?line:line.substring(eq+3));
            while (use.find()) users.computeIfAbsent(use.group(),k->new ArrayList<>()).add(line);
        }
        for (String seed:l.initial.keySet()) {
            if (seed.equals(l.index) || l.next.containsValue(seed)) continue;
            String current=seed, target=l.next.get(seed);
            List<String> path=new ArrayList<>(), terms=new ArrayList<>();
            List<Boolean> subtract=new ArrayList<>();
            while (!current.equals(target) && !l.next.containsValue(current)) {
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
            List<String> original=l.body.lines;
            List<String> grouped=new ArrayList<>();
            for (String line:original) {
                if (!path.contains(line)) { grouped.add(line); continue; }
                if (!line.equals(path.get(path.size()-1))) continue;
                String term=terms.get(0);
                for (int i=1;i<terms.size();i++) {
                    String op=subtract.get(i).equals(subtract.get(0))?"add":"sub";
                    term=appendInstruction(grouped,op+" i32 "+term+", "+terms.get(i));
                }
                grouped.add(target+" = "+(subtract.get(0)?"sub":"add")+" i32 "+seed+", "+term);
            }
            l.body.lines=grouped;
            if (vectorize(blocks,l,inclusive,reverse)) return true;
            l.body.lines=original;
        }
        return false;
    }

    boolean vectorize(Map<String,BasicBlock> blocks, Loop l, boolean inclusive,boolean reverse) {
        if (l.initial.size()>3 || l.instructions().size()>38) return false;
        if (new HashSet<>(l.next.values()).size()!=l.next.size()) return false;
        int width=16;
        Integer start=constant(l.start()), end=constant(l.limit);
        long count=start==null || end==null?Long.MAX_VALUE:(reverse?(long)start-end:(long)end-start)+(inclusive?1:0);
        if (count<width) return false;
        if (count>=64 && new PackedCount(this,l,inclusive,reverse).emit(blocks,compact)) return true;
        Map<String,String> seeds=new LinkedHashMap<>(), extrema=new LinkedHashMap<>();
        Winner winner=indexedExtremum(l,reverse);
        if (winner!=null && count==Long.MAX_VALUE && l.instructions().size()==6
                && RankedExtremum.interval(this,blocks,l,winner,reverse,inclusive,privateLoads)) return true;

        if (winner!=null && count>=24 && count<=Integer.MAX_VALUE && l.instructions().size()==6
                && new RankedExtremum(this,l,winner,reverse,(int)count).emit(blocks,privateLoads,compact)) return true;
        boolean fixed=winner!=null && count<=48 && l.instructions().size()<=14
                && (!inclusive || end!=(reverse?Integer.MIN_VALUE:Integer.MAX_VALUE));
        if (fixed) width=((int)count/4)*4;
        String prefix=null, rule=null;
        for (String name:l.initial.keySet()) {
            if (name.equals(l.index)) continue;
            if (winner!=null && winner.includes(name)) {
                seeds.put(name,optimizedName());
                continue;
            }
            int uses=0;
            boolean updated=false, observed=false;
            String operation=null;
            for (String line:l.instructions()) {
                Matcher m=REGISTER.matcher(line);
                while(m.find()) {
                    if (m.group().equals(name)) uses++;
                    if (m.group().equals(l.next.get(name)) && m.start()!=0) observed=true;
                }
                if (line.startsWith(l.next.get(name)+" = ")) {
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
            if (!updated || uses!=(extrema.containsKey(name)?2:1) || l.initial.containsKey(l.next.get(name))) return false;
            if (observed) {
                if (l.initial.size()!=2 || l.initial.get(name).equals("undef")) return false;
                prefix=name;
                rule=operation;
            }
            seeds.put(name,optimizedName());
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
        boolean countedStore=l.initial.size()==1 && count>=64 && count<=Integer.MAX_VALUE
                && finalIndex>=Integer.MIN_VALUE && finalIndex<=Integer.MAX_VALUE
                && l.instructions().size()<=16
                && l.instructions().stream().anyMatch(v->READ32.matcher(v).matches())
                && l.instructions().stream().anyMatch(v->WRITE32.matcher(v).matches())
                && l.instructions().stream().anyMatch(v->v.contains(" = srem i32 "));
        if (countedStore) {
            for (int w=16;w<=32;w+=4) if (count%w<count%width) width=w;
        }
        VectorPack pack=storePlan(l,blocks.get("entry"),inclusive,reverse);
        pack.prefixState=prefix;
        pack.prefixRule=rule;
        pack.boundPrefix();
        pack.allowGuards=true;
        pack.reverse=reverse;
        String iv=optimizedName();
        Map<String,String> sums=new LinkedHashMap<>(seeds);
        Map<String,String> alternate=new LinkedHashMap<>();
        if (winner!=null) for (String name:seeds.keySet()) alternate.put(name,optimizedName());
        Map<String,String> odd=new LinkedHashMap<>(alternate);
        for (int pos=0;pos<width;pos+=4) {
            String sub=reverse && pos==0 ? appendInstruction(pack.lines,"add i32 "+iv+", -3") : iv;
            boolean positiveIndex=reverse?end!=null && end>=0:
                    start!=null && start>=0 && (!inclusive || (end!=null && end<Integer.MAX_VALUE));
            if (!pack.emitPack(sub,pos,winner!=null && pos%8==4?odd:sums,positiveIndex)) return false;
        }
        if ((pack.addresses.isEmpty() && sums.isEmpty()) || odd.containsValue(null)) return false;
        if (!pack.checkOffsets(inclusive) || !pack.legalMemory(new MemoryFlow(blocks.values())) || sums.containsValue(null)) return false;

        if (winner!=null && winner.last && start==null)
            pack.guards.add(appendInstruction(pack.setup,"icmp ne i32 "+l.start()+", "+winner.startPosition(l,reverse)));
        if (winner!=null && inclusive) {
            int extreme=reverse?Integer.MIN_VALUE:Integer.MAX_VALUE;
            if (end!=null && end==extreme) return false;
            if (end==null) pack.guards.add(appendInstruction(pack.setup,"icmp ne i32 "+l.limit+", "+extreme));
        }
        BasicBlock fast=new BasicBlock("p6vec"+nextOptimized++), exit=new BasicBlock("p6end"+nextOptimized++);
        String wide=appendInstruction(pack.setup,"sext i32 "+l.limit+" to i64");
        String threshold=appendInstruction(pack.setup,(reverse?"add":"sub")+" i64 "+wide+", "+(width-(inclusive?2:1)));
        String first=appendInstruction(pack.setup,"sext i32 "+l.start()+" to i64");
        String test=reverse?"icmp sgt i64 ":"icmp slt i64 ";
        String enter=appendInstruction(pack.setup,test+first+", "+threshold);
        for (String safe:pack.guards) enter=appendInstruction(pack.setup,"and i1 "+enter+", "+safe);
        String inc=appendInstruction(pack.lines,"add i32 "+iv+", "+(reverse?-width:width));
        String wideNext=appendInstruction(pack.lines,"sext i32 "+inc+" to i64");
        String repeat=appendInstruction(pack.lines,test+wideNext+", "+threshold);
        fast.lines.add(iv+" = phi i32 [ "+l.start()+", %"+l.before.name+" ], [ "+inc+", %"+fast.name+" ]");
        Map<String,String> direct=new LinkedHashMap<>();
        direct.put(iv,l.start());
        for (String name:seeds.keySet()) {
            String init=extrema.containsKey(name) || name.equals(prefix)?splat(pack.setup,l.initial.get(name)):"zeroinitializer";
            if (winner!=null && winner.includes(name))
                init=splat(pack.setup,name.equals(winner.value)?l.initial.get(name):winner.startPosition(l,reverse));
            direct.put(seeds.get(name),init);
            if (winner!=null) direct.put(alternate.get(name),init);
            fast.lines.add(seeds.get(name)+" = phi "+V4+" [ "+init+", %"+l.before.name+" ], [ "+sums.get(name)+", %"+fast.name+" ]");
            if (winner!=null) fast.lines.add(alternate.get(name)+" = phi "+V4+" [ "+init+", %"+l.before.name+" ], [ "+odd.get(name)+", %"+fast.name+" ]");
        }
        fast.lines.addAll(pack.lines);
        fast.lines.add("br i1 "+repeat+", label %"+fast.name+", label %"+exit.name);
        Map<String,String> tail=new LinkedHashMap<>();
        tail.put(l.index,inc);
        if (winner!=null) {
            joinWinners(exit.lines,winner,reverse,sums,odd);
            combineWinner(exit.lines,l,winner,reverse,sums,tail);
        }
        for (String name:seeds.keySet()) {
            if (winner!=null && winner.includes(name)) continue;
            if (name.equals(prefix)) {
                tail.put(name,appendInstruction(exit.lines,"extractelement "+V4+" "+sums.get(name)+", i32 "+(reverse?0:3)));
                continue;
            }
            String sum=l.initial.get(name);
            for (int j=0;j<4;j++) {
                String lane=appendInstruction(exit.lines,"extractelement "+V4+" "+sums.get(name)+", i32 "+j);
                if (extrema.containsKey(name)) {
                    String take=appendInstruction(exit.lines,"icmp "+extrema.get(name)+" i32 "+lane+", "+sum);
                    sum=appendInstruction(exit.lines,"select i1 "+take+", i32 "+lane+", i32 "+sum);
                } else sum=appendInstruction(exit.lines,"add i32 "+sum+", "+lane);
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
                    if (at>=0) names.put(line.substring(0,at),optimizedName());
                    straight.add(renameValues(line,names));
                }
                for (String n:l.initial.keySet()) tail.put(n,renameValues(l.next.get(n),names));
            }
            l.before.lines.addAll(l.before.lines.size()-1,straight);
            String cond=l.condition();
            String endBlock=terminator(l.head).substring(terminator(l.head).lastIndexOf('%')+1);
            l.head.lines.clear();
            for (String n:l.initial.keySet()) l.head.lines.add(n+" = add i32 "+tail.get(n)+", 0");
            l.head.lines.add(cond+" = icmp eq i32 0, 1");
            l.head.lines.add("br label %"+endBlock);
            blocks.remove(l.body.name);
            return true;
        }
        exit.lines.add("br label %"+l.head.name);
        l.before.lines.remove(l.before.lines.size()-1);
        l.before.lines.addAll(pack.setup);
        l.before.lines.add("br i1 "+enter+", label %"+fast.name+", label %"+l.head.name);
        for(int i=0;i<l.initial.size();i++) {
            String line=l.head.lines.get(i);
            String name=line.substring(0,line.indexOf(" = "));
            l.head.lines.set(i,line+", [ "+tail.get(name)+", %"+exit.name+" ]");
        }
        blocks.put(fast.name,fast);
        blocks.put(exit.name,exit);
        if (pack.activePrefix!=null && count>=256 && seeds.size()==1
                && pack.activePrefix.branch(blocks,l,fast,seeds.get(prefix),rule,reverse)) return true;
        if (!inclusive && !reverse && !seeds.isEmpty())
            new CycleReduction(this).run(blocks,l,l.head,fast);
        return true;
    }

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
                String input=appendInstruction(out,"zext i32 "+current.getOrDefault(key,key)+" to i64");
                String term=appendInstruction(out,"mul i64 "+input+", "+(coefficients[i]*m));
                low=low.equals("0")?term:appendInstruction(out,"add i64 "+low+", "+term);
            }
            String fraction=appendInstruction(out,"zext i64 "+low+" to i128");
            String product=appendInstruction(out,"mul i128 "+fraction+", "+mod);
            String high=appendInstruction(out,"lshr i128 "+product+", 64");
            return appendInstruction(out,"trunc i128 "+high+" to i32");
        }
        String sum=Long.toString(coefficients[count]);
        long bound=coefficients[count];
        for (int i=0;i<count;i++) {
            long k=coefficients[i];
            if (k==0) continue;
            String symbol=plan.symbols().get(i);
            String value=current.getOrDefault(symbol,symbol);
            String term=appendInstruction(out,"zext i32 "+value+" to i64");
            if (k!=1) term=appendInstruction(out,"mul i64 "+term+", "+k);
            long upper=k*Integer.MAX_VALUE;
            if (bound>Long.MAX_VALUE-upper) {
                sum=appendInstruction(out,"urem i64 "+sum+", "+mod);
                bound=mod-1;
            }
            sum=sum.equals("0") ? term : appendInstruction(out,"add i64 "+sum+", "+term);
            bound+=upper;
        }
        if (bound>=mod) sum=appendInstruction(out,"urem i64 "+sum+", "+mod);
        return appendInstruction(out,"trunc i64 "+sum+" to i32");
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
        for (String name:l.initial.keySet()) {
            if (name.equals(l.index) || (requested!=null && !name.equals(requested))) continue;
            String seed=l.initial.get(name);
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
                if (dst.equals(l.next.get(name)) && op.group(1).equals("srem") && k>1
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
        String d=appendInstruction(setup,"zext i32 "+plan.variable()+" to i64");
        String top=appendInstruction(setup,"udiv i64 -1, "+d);
        String m=appendInstruction(setup,"add i64 "+top+", 1");
        String wide=appendInstruction(setup,"zext i64 "+d+" to i128");
        List<Weight> weights=new ArrayList<>();
        String a="1", b="0", c="0";
        for (int j=0;j<plan.width();j++) {
            a=weightStep(setup,a,plan.a(),0,d);
            b=weightStep(setup,b,plan.a(),plan.b(),d);
            c=weightStep(setup,c,plan.a(),plan.c()+j*plan.b(),d);
            weights.add(new Weight(appendInstruction(setup,"mul i64 "+a+", "+m),
                    b.equals("0")?null:appendInstruction(setup,"mul i64 "+b+", "+m),
                    c.equals("0")?null:appendInstruction(setup,"mul i64 "+c+", "+m)));
        }
        return new RuntimeWeights(wide,weights);
    }

    private String weightStep(List<String> setup,String value,long scale,long bias,String divisor) {
        if (value.equals("0") && bias==0) return "0";
        String product=appendInstruction(setup,"mul i64 "+value+", "+scale);
        if (bias!=0) product=appendInstruction(setup,"add i64 "+product+", "+bias);
        return appendInstruction(setup,"urem i64 "+product+", "+divisor);
    }

    private Map<String,String> indexedLanes(Loop l,IndexedRecurrence plan,List<String> lines,
                                           Map<String,String> start,String phase,int count,Map<String,Span> bounds,
                                           RuntimeWeights weights) {
        String result=l.next.get(plan.state());
        long d=plan.modulus(), m=Long.divideUnsigned(-1L,d)+1;
        long a=1,b=0,c=0;
        String x=appendInstruction(lines,"zext i32 "+start.get(plan.state())+" to i64");
        Integer fixed=constant(phase);
        String f=fixed==null?appendInstruction(lines,"zext i32 "+phase+" to i64"):phase;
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
                if (eq>=0) names.put(dst,optimizedName());
                if (dst.equals(result)) {
                    long constant=fixed==null?c:(c+b*fixed)%d;
                    Weight w=weights==null?new Weight(Long.toString(a*m),
                            b!=0 && fixed==null?Long.toString(b*m):null,constant==0?null:Long.toString(constant*m))
                            :weights.lanes.get(j);
                    String low=appendInstruction(lines,"mul i64 "+x+", "+w.a);
                    if (w.b!=null) {
                        String term=appendInstruction(lines,"mul i64 "+f+", "+w.b);
                        low=appendInstruction(lines,"add i64 "+low+", "+term);
                    }
                    if (w.c!=null) low=appendInstruction(lines,"add i64 "+low+", "+w.c);
                    String wide=appendInstruction(lines,"zext i64 "+low+" to i128");
                    String prod=appendInstruction(lines,"mul i128 "+wide+", "+(weights==null?Long.toString(d):weights.wide));
                    String high=appendInstruction(lines,"lshr i128 "+prod+", 64");
                    lines.add(names.get(dst)+" = trunc i128 "+high+" to i32");
                    bounds.put(names.get(dst),new Span(0,d-1));
                } else if (dst.equals(l.next.get(l.index))) {
                    lines.add(names.get(dst)+" = add i32 "+start.get(l.index)+", "+(j+1));
                } else if (plan.period()!=0 && line.endsWith(" = srem i32 "+l.index+", "+plan.period())) {
                    lines.add(names.get(dst)+" = add i32 "+phase+", "+j);
                } else lines.add(renameValues(line,names));
            }
            current=new LinkedHashMap<>();
            for (String name:l.initial.keySet()) current.put(name,renameValues(l.next.get(name),names));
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
                            width%k==0 && extra%k==0 ? Integer.toString(first%k) : optimizedName());
                        bounds.put(dst,new Span(0,c-1));
                        int offset=j%c;
                        if (offset==0) line=dst+" = add i32 "+phase+", 0";
                        else {
                            String diff=appendInstruction(lines,"add i32 "+phase+", "+(offset-c));
                            String sign=appendInstruction(lines,"ashr i32 "+diff+", 31");
                            String fix=appendInstruction(lines,"and i32 "+sign+", "+c);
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
            String edges="[ "+first%d+", %"+l.before.name+" ], [ "+full+", %"+body.name+" ]";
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
        String small=appendInstruction(out,"icmp slt i32 "+phase+", "+(d-k));
        String plain=appendInstruction(out,"add i32 "+phase+", "+k);
        String reduced=appendInstruction(out,"add i32 "+phase+", "+(k-d));
        return appendInstruction(out,"select i1 "+small+", i32 "+plain+", i32 "+reduced);
    }

    private void indexedStream(Map<String,BasicBlock> blocks,Loop l,BasicBlock fallback,
                               Map<String,String> fastNames,Map<String,Span> bounds,int first) {
        IndexedRecurrence plan=IndexedRecurrence.analyze(l.index,l.initial,l.next,l.instructions(),first);
        if (plan==null) return;
        int width=plan.width(), p=plan.period(), tail=p%width;
        Integer end=constant(l.limit);
        int minimum=plan.variable()==null ? width : 128;
        if ((long)first+minimum>plan.cap() || end!=null && (end>plan.cap() || (long)end-first<minimum)) return;
        List<String> setup=l.before.lines;
        setup.remove(setup.size()-1);
        String enter=appendInstruction(setup,"icmp sge i32 "+l.limit+", "+(first+minimum));
        if (plan.cap()<Integer.MAX_VALUE) {
            String safe=appendInstruction(setup,"icmp sle i32 "+l.limit+", "+plan.cap());
            enter=appendInstruction(setup,"and i1 "+enter+", "+safe);
        }
        String seed=l.initial.get(plan.state());
        RuntimeWeights weights=null;
        if (plan.variable()!=null) {
            String positive=appendInstruction(setup,"icmp ule i32 "+plan.variable()+", "+plan.modulus());
            String small=appendInstruction(setup,"icmp ult i32 "+seed+", "+plan.variable());
            String safe=appendInstruction(setup,"and i1 "+small+", "+positive);
            enter=appendInstruction(setup,"and i1 "+enter+", "+safe);
            BasicBlock init=new BasicBlock("p6weights"+nextOptimized++);
            setup.add("br i1 "+enter+", label %"+init.name+", label %"+fallback.name);
            blocks.put(init.name,init);
            l=new Loop(init,l.head,l.body,l.initial,l.next,l.index,l.limit);
            setup=init.lines;
            weights=runtimeWeights(plan,setup);
            enter=null;
        } else if (constant(seed)==null) {
            String small=appendInstruction(setup,"icmp ult i32 "+seed+", "+plan.modulus());
            enter=appendInstruction(setup,"and i1 "+enter+", "+small);
        }
        BasicBlock batch=new BasicBlock("p6indexed"+nextOptimized++);
        Map<String,String> state=new LinkedHashMap<>();
        for (String key:l.initial.keySet()) state.put(key,optimizedName());
        bounds.put(state.get(l.index),new Span(first,plan.cap()-width));
        bounds.put(state.get(plan.state()),new Span(0,plan.modulus()-1L));
        Set<String> checks=new LinkedHashSet<>();
        Span observed=new Span(0,plan.modulus()-1L);
        Map<String,Span> ranges=inductionRanges(l,checks,Map.of(plan.state(),observed,l.next.get(plan.state()),observed));
        if (checks.isEmpty() || checks.equals(Set.of(plan.state())))
            ranges.forEach((name,span)->bounds.put(state.get(name),span));
        String phase=p==0?state.get(l.index):optimizedName();
        Map<String,String> after=indexedLanes(l,plan,batch.lines,state,phase,width,bounds,weights);
        String nextPhase=p==0?null:appendInstruction(batch.lines,"add i32 "+phase+", "+width);
        if (tail==0) {
            if (p!=0) {
                String wrap=appendInstruction(batch.lines,"icmp eq i32 "+nextPhase+", "+p);
                String cycle=appendInstruction(batch.lines,"select i1 "+wrap+", i32 0, i32 "+nextPhase);
                batch.lines.add(0,phase+" = phi i32 [ 0, %"+l.before.name+" ], [ "+cycle+", %"+batch.name+" ]");
            }
            finishBatch(blocks,l,fallback,fastNames,batch,enter,width,state,after);
            rollResidue(l,batch,null,width,0,state.get(l.index),bounds);
            return;
        }

        BasicBlock edge=new BasicBlock("p6edge"+nextOptimized++), rest=new BasicBlock("p6rest"+nextOptimized++);
        String last=appendInstruction(setup,"sub i32 "+l.limit+", "+width);
        setup.add(enter==null ? "br label %"+batch.name : "br i1 "+enter+", label %"+batch.name+", label %"+fallback.name);
        String enough=appendInstruction(batch.lines,"icmp sle i32 "+after.get(l.index)+", "+last);
        String inside=appendInstruction(batch.lines,"icmp sle i32 "+nextPhase+", "+(p-width));
        String repeat=appendInstruction(batch.lines,"and i1 "+enough+", "+inside);
        batch.lines.add("br i1 "+repeat+", label %"+batch.name+", label %"+edge.name);
        edge.lines.add("br i1 "+enough+", label %"+rest.name+", label %"+fallback.name);
        Map<String,String> partial=indexedLanes(l,plan,rest.lines,after,Integer.toString(p-tail),tail,bounds,weights);
        String again=appendInstruction(rest.lines,"icmp sle i32 "+partial.get(l.index)+", "+last);
        rest.lines.add("br i1 "+again+", label %"+batch.name+", label %"+fallback.name);
        batch.lines.add(0,phase+" = phi i32 [ 0, %"+l.before.name+" ], [ "+nextPhase+", %"+batch.name
                +" ], [ 0, %"+rest.name+" ]");
        int pos=0;
        for (String key:l.initial.keySet()) {
            String in=", [ "+partial.get(key)+", %"+rest.name+" ]";
            batch.lines.add(pos,state.get(key)+" = phi i32 [ "+l.initial.get(key)+", %"+l.before.name
                    +" ], [ "+after.get(key)+", %"+batch.name+" ]"+in);
            if (!fallback.lines.get(pos).startsWith(fastNames.get(key)+" = phi ")) throw new IllegalStateException();
            fallback.lines.set(pos,fallback.lines.get(pos)+", [ "+after.get(key)+", %"+edge.name+" ]"+in);
            pos++;
        }
        blocks.put(batch.name,batch);
        blocks.put(edge.name,edge);
        blocks.put(rest.name,rest);
        rollResidue(l,batch,rest,width,tail,state.get(l.index),bounds);
    }

    private void expandObservedRecurrence(Map<String,BasicBlock> blocks, Loop l, BasicBlock fallback,
                                          Map<String,String> fastNames,Map<String,Span> bounds) {
        int width=8;
        Integer first=constant(l.start());
        if (first==null || first<0 || first>Integer.MAX_VALUE-width || l.initial.size()>5 || l.instructions().size()>20) return;
        StreamUpdate update=independentUpdate(l,null);
        if (update==null) {
            indexedStream(blocks,l,fallback,fastNames,bounds,first);
            return;
        }
        String value=update.state, result=l.next.get(value);
        long d=update.modulus, multiplier=Long.divideUnsigned(-1L,d)+1;
        List<String> setup=l.before.lines;
        setup.remove(setup.size()-1);
        String enter=appendInstruction(setup,"icmp sge i32 "+l.limit+", "+(first+width));
        if (constant(l.initial.get(value))==null) {
            String safe=appendInstruction(setup,"icmp ult i32 "+l.initial.get(value)+", "+d);
            enter=appendInstruction(setup,"and i1 "+enter+", "+safe);
        }
        BasicBlock group=new BasicBlock("p6stream"+nextOptimized++);
        Map<String,String> state=new LinkedHashMap<>();
        for (String name:l.initial.keySet()) state.put(name,optimizedName());
        bounds.put(state.get(l.index),new Span(first,Integer.MAX_VALUE-width));
        bounds.put(state.get(value),new Span(0,d-1));
        Set<String> checks=new LinkedHashSet<>();
        Map<String,Span> ranges=inductionRanges(l,checks);
        if (checks.isEmpty() || checks.equals(Set.of(value)))
            ranges.forEach((name,span)->bounds.put(state.get(name),span));
        String x=appendInstruction(group.lines,"zext i32 "+state.get(value)+" to i64");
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
                if (at>=0) names.put(dst,optimizedName());
                if (dst.equals(result)) {
                    String low=appendInstruction(group.lines,"mul i64 "+x+", "+(scale*multiplier));
                    if (offset!=0) low=appendInstruction(group.lines,"add i64 "+low+", "+(offset*multiplier));
                    String fraction=appendInstruction(group.lines,"zext i64 "+low+" to i128");
                    String prod=appendInstruction(group.lines,"mul i128 "+fraction+", "+d);
                    String high=appendInstruction(group.lines,"lshr i128 "+prod+", 64");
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
            for (String name:l.initial.keySet()) after.put(name,renameValues(l.next.get(name),names));
        }
        finishBatch(blocks,l,fallback,fastNames,group,enter,width,state,after);
        rollResidue(l,group,null,width,0,state.get(l.index),bounds);
    }

    private record Accumulation(String state,String sum,String result,String term,int modulus,int multiplier) {}

    private static int inputScale(Matcher op,String state) {
        if (!op.matches()) return 0;
        boolean left=state.equals(op.group(2));
        if (!left && !state.equals(op.group(3))) return 0;
        Integer n=constant(op.group(left?3:2));
        if (n==null) return 0;
        if (op.group(1).equals("mul")) return n;
        return left && op.group(1).equals("shl") && n>=0 && n<=30?1<<n:0;
    }

    private Accumulation reduction(Loop l) {
        if (l.initial.size()!=2 || l.instructions().size()>24) return null;
        String state=null;
        for (String name:l.initial.keySet()) if (!name.equals(l.index)) state=name;
        if (state==null || l.initial.get(state).equals("undef")) return null;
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
        String result=l.next.get(state);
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
        if (a==null || !terminator(l.before).equals("br label %"+l.head.name)) return false;
        long end=(long)constant(l.start())+(long)trips*step;
        String seed=l.initial.get(a.state), product=null;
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
        Map<String,String> scalar=new LinkedHashMap<>(l.initial);
        scalar.put(l.condition(),"true");
        List<String> terms=new ArrayList<>(List.of(seed));
        Map<String,String> names=new LinkedHashMap<>(l.initial);
        names.put(l.condition(),"true");
        for (int i=0;i<trips;i++) {
            names.put(l.index,Long.toString(constant(l.start())+(long)i*step));
            scalar.put(l.index,names.get(l.index));
            for (String line:l.instructions()) {
                int at=line.indexOf(" = ");
                String name=line.substring(0,at);
                boolean delayed=name.equals(product) || name.equals(a.sum) || name.equals(a.result);
                String temp=appendInstruction(slow,renameValues(line.substring(at+3),scalar));
                if (loads.containsKey(name)) bounds.put(temp,loads.get(name));
                scalar.put(name,temp);
                if (delayed) continue;
                String value=appendInstruction(source,renameValues(line.substring(at+3),names));
                if (loads.containsKey(name)) bounds.put(value,loads.get(name));
                if (name.equals(a.term)) terms.add(value);
                names.put(name,value);
            }
            if (i==0) split=source.size();
            scalar.put(a.state,scalar.get(a.result));
        }
        if (terms.size()!=trips+1) throw new IllegalStateException("unmatched private term");
        String mask=reducePairs(source,"or i32",terms);
        String ok=appendInstruction(source,"icmp ule i32 "+mask+", "+cap);
        BasicBlock fast=new BasicBlock("p6weighted"+nextOptimized++);
        List<String> pieces=new ArrayList<>(),lines=fast.lines;
        for (int i=0;i<terms.size();i++) {
            if (powers[i]==0) continue;
            String t=terms.get(i);
            pieces.add(powers[i]==1?t:appendInstruction(lines,"mul i32 "+t+", "+powers[i]));
        }
        String total=reducePairs(lines,"add i32",pieces);

        if (pieces.size()>1) bounds.put(total,new Span(0,sum*cap));
        String answer=appendInstruction(lines,"srem i32 "+total+", "+a.modulus);
        source.add("br i1 "+ok+", label %"+fast.name+", label %"+l.body.name);
        l.before.lines.remove(l.before.lines.size()-1);
        BasicBlock check=new BasicBlock("p6more"+nextOptimized++);
        l.before.lines.addAll(source.subList(0,split));
        String first=appendInstruction(l.before.lines,"icmp ule i32 "+terms.get(1)+", "+cap);
        l.before.lines.add("br i1 "+first+", label %"+check.name+", label %"+l.body.name);
        check.lines.addAll(source.subList(split,source.size()));
        blocks.put(check.name,check);
        lines.add("br label %"+l.head.name);
        slow.add("br label %"+l.head.name);
        l.body.lines=slow;
        String compare=l.head.lines.get(l.head.lines.size()-2);
        l.head.lines=new ArrayList<>(List.of(
                a.state+" = phi i32 [ "+answer+", %"+fast.name+" ], [ "+scalar.get(a.state)+", %"+l.body.name+" ]",
                l.index+" = add i32 "+end+", 0",compare,"br label %"+exit));
        blocks.put(fast.name,fast);
        return true;
    }

    String horizontal(List<String> code,String op,String value) {
        for (String shuffle:List.of("2, i32 3, i32 0, i32 1","1, i32 0, i32 3, i32 2")) {
            String other=appendInstruction(code,"shufflevector "+V4+" "+value+", "+V4+" poison, "+V4+" <i32 "+shuffle+">");
            value=appendInstruction(code,op+" "+V4+" "+value+", "+other);
        }
        return appendInstruction(code,"extractelement "+V4+" "+value+", i32 0");
    }

    private boolean vectorTerms(Loop l,Accumulation a,String iv,int width,boolean reverse,List<String> setup,
                                List<String> code,List<String> terms) {
        BasicBlock reduced=new BasicBlock(l.body.name);
        for (String line:l.body.lines)
            if (!line.startsWith(a.sum+" = ") && !line.startsWith(a.result+" = ")) reduced.lines.add(line);
        VectorPack pack=new VectorPack(new Loop(l.before,l.head,reduced,l.initial,l.next,l.index,l.limit));
        pack.reverse=reverse;
        String first=reverse?appendInstruction(pack.lines,"sub i32 "+iv+", 3"):iv;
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
                renames.put(dest,optimizedName());
                code.add(renameValues(line,renames));
            }
        }
        return terms.size()==width && partial==null && scaled==null;
    }

    private String reducePairs(List<String> code,String op,List<String> terms) {
        while (terms.size()>1) {
            List<String> combined=new ArrayList<>();
            for (int i=0;i<terms.size();i+=2)
                combined.add(i+1==terms.size()?terms.get(i):appendInstruction(code,op+" "+terms.get(i)+", "+terms.get(i+1)));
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
        String ok=appendInstruction(code,"icmp ule i32 "+mask+", "+cap);

        long scale=magic?Long.divideUnsigned(-1L,d)+1:1;
        List<String> parts=new ArrayList<>();
        for (int i=0;i<weights.length;i++) {
            long weight=weights[i]*scale;
            if (weight==0) {
                parts.add("0");
                continue;
            }
            String v=appendInstruction(code,"zext i32 "+terms.get(i)+" to i64");
            parts.add(weight==1?v:appendInstruction(code,"mul i64 "+v+", "+weight));
        }
        String total=reducePairs(code,"add i64",parts);
        if (power!=0) {
            String seed=appendInstruction(code,"zext i32 "+carry+" to i64");
            if (power*scale!=1) seed=appendInstruction(code,"mul i64 "+seed+", "+(power*scale));
            total=appendInstruction(code,"add i64 "+seed+", "+total);
        }
        String value;
        if (magic) {
            String wide=appendInstruction(code,"zext i64 "+total+" to i128");
            String p=appendInstruction(code,"mul i128 "+wide+", "+d);
            String r=appendInstruction(code,"lshr i128 "+p+", 64");
            value=appendInstruction(code,"trunc i128 "+r+" to i32");
        } else {
            String r=appendInstruction(code,"urem i64 "+total+", "+d);
            value=appendInstruction(code,"trunc i64 "+r+" to i32");
        }
        return new WeightedResult(ok,value);
    }

    private boolean deferRemainder(Map<String,BasicBlock> blocks, Loop l, BasicBlock fallback,
                                    BasicBlock unrolled,int factor, Map<String,String> fastNames,
                                    boolean reverse,boolean inclusive) {
        Accumulation a=reduction(l);
        Integer start=constant(l.start()), end=constant(l.limit);
        if (a==null || l.start().equals("undef") || l.limit.equals("undef")) return false;

        if (reverse) {
            if (end==null || end<0 || end>Integer.MAX_VALUE-32) return false;
        } else if (inclusive || (start!=null && (start<0 || start>Integer.MAX_VALUE-32))) return false;
        String seed=l.initial.get(a.state);
        Integer base=constant(seed);
        if (base!=null && (base<0 || base>=a.modulus)) return false;
        Map<String,String> state=new LinkedHashMap<>();
        for (String name:l.initial.keySet()) state.put(name,optimizedName());
        String iv=state.get(l.index), carry=state.get(a.state);
        BasicBlock group=new BasicBlock("p6sum"+nextOptimized++);
        List<String> setup=new ArrayList<>(), code=group.lines, terms=new ArrayList<>();
        int width=32;
        boolean vector=a.multiplier==1 && vectorTerms(l,a,iv,width,reverse,setup,code,terms);
        if (!vector) {
            width=factor;
            terms.clear();
            if (!scalarTerms(unrolled,a,fastNames,l.index,iv,width,code,terms)) return false;
        }
        int distance=width-(inclusive?1:0);
        if (start!=null && end!=null && (reverse?(long)start-end:(long)end-start)<distance) return false;
        String type=vector?V4:"i32";

        String ok,result;
        if (a.multiplier==1) {
            String total=reducePairs(code,"add "+type,terms);
            String mask=reducePairs(code,"or "+type,terms);
            if (vector) {
                total=horizontal(code,"add",total);
                mask=horizontal(code,"or",mask);
            }
            long cap=(Integer.MAX_VALUE+1L-a.modulus)/width;
            ok=appendInstruction(code,"icmp ule i32 "+mask+", "+cap);
            total=appendInstruction(code,"add i32 "+carry+", "+total);
            result=appendInstruction(code,"srem i32 "+total+", "+a.modulus);
        } else {
            WeightedResult rolled=weightedReduction(code,a,carry,terms,reducePairs(code,"or i32",terms));
            ok=rolled.valid;
            result=rolled.value;
        }
        String next=appendInstruction(code,"add i32 "+iv+", "+(reverse?-width:width));
        String accepted=appendInstruction(code,"select i1 "+ok+", i32 "+result+", i32 "+carry);
        String consumed=appendInstruction(code,"select i1 "+ok+", i32 "+next+", i32 "+iv);
        String enough,more;
        if (reverse) {
            enough=appendInstruction(setup,"icmp sge i32 "+l.start()+", "+(end+distance));
            more=appendInstruction(code,"icmp sge i32 "+next+", "+(end+distance));
        } else {
            String limit=appendInstruction(setup,"sub i32 "+l.limit+", "+distance);
            if (start!=null) enough=appendInstruction(setup,"icmp sge i32 "+l.limit+", "+(start+distance));
            else {
                String wide=appendInstruction(setup,"icmp sge i32 "+l.limit+", "+distance);
                String safe=appendInstruction(setup,"icmp ule i32 "+l.start()+", "+limit);
                enough=appendInstruction(setup,"and i1 "+wide+", "+safe);
            }
            more=appendInstruction(code,"icmp sle i32 "+next+", "+limit);
        }
        if (base==null) {
            String valid=appendInstruction(setup,"icmp ult i32 "+seed+", "+a.modulus);
            enough=appendInstruction(setup,"and i1 "+enough+", "+valid);
        }
        String repeat=appendInstruction(code,"and i1 "+ok+", "+more);
        code.add("br i1 "+repeat+", label %"+group.name+", label %"+fallback.name);
        int pos=0;
        for (String name:l.initial.keySet()) {
            boolean counter=name.equals(l.index);
            String in=counter?next:result, out=counter?consumed:accepted;
            code.add(pos,state.get(name)+" = phi i32 [ "+l.initial.get(name)+", %"+l.before.name+" ], [ "+in+", %"+group.name+" ]");
            if (!fallback.lines.get(pos).startsWith(fastNames.get(name)+" = phi ")) throw new IllegalStateException();
            fallback.lines.set(pos,fallback.lines.get(pos)+", [ "+out+", %"+group.name+" ]");
            pos++;
        }
        l.before.lines.remove(l.before.lines.size()-1);
        l.before.lines.addAll(setup);
        l.before.lines.add("br i1 "+enough+", label %"+group.name+", label %"+fallback.name);
        blocks.put(group.name,group);
        return true;
    }

    private String applyAffine(BasicBlock block,String x,String a,String b,String mod,boolean narrow,
                               Map<String,Span> bounds) {
        List<String> lines=block.lines;
        if (mod==null || narrow) {
            String product=appendInstruction(lines,"mul i32 "+x+", "+a);
            String sum=appendInstruction(lines,"add i32 "+product+", "+b);
            if (mod==null) return sum;
            long d=constant(mod);
            bounds.put(sum,new Span(0,d*(d-1)));
            return appendInstruction(lines,"srem i32 "+sum+", "+mod);
        }
        String wx=appendInstruction(lines,"zext i32 "+x+" to i64");
        String wa=appendInstruction(lines,"zext i32 "+a+" to i64");
        String wb=appendInstruction(lines,"zext i32 "+b+" to i64");
        String wd=appendInstruction(lines,"zext i32 "+mod+" to i64");
        String product=appendInstruction(lines,"mul i64 "+wx+", "+wa);
        String sum=appendInstruction(lines,"add i64 "+product+", "+wb);
        String rem=appendInstruction(lines,"urem i64 "+sum+", "+wd);
        return appendInstruction(lines,"trunc i64 "+rem+" to i32");
    }

    private boolean composePowers(Map<String,BasicBlock> blocks, Loop l,BasicBlock fallback,Map<String,Span> bounds) {
        AffinePower plan=AffinePower.match(l.index,l.initial,l.next,l.instructions());
        Integer start=constant(l.start()), end=constant(l.limit);
        if (plan==null || start==null || start<0 || start>Integer.MAX_VALUE-16 || (end!=null && end<start+16)) return false;
        String a=plan.multiplier(), b=plan.offset(), s=l.initial.get(plan.key()), mod=plan.modulus();
        Integer d=mod==null?null:constant(mod);
        if (d!=null && d<=1) return false;
        boolean narrow=d!=null && d<=46340;
        List<String> pre=new ArrayList<>();
        String valid=appendInstruction(pre,"icmp sge i32 "+l.limit+", "+(start+16));
        if (mod!=null) {
            String positive=appendInstruction(pre,"icmp sgt i32 "+mod+", 1");
            valid=appendInstruction(pre,"and i1 "+valid+", "+positive);
            for (String val:List.of(a,b,s)) {
                String test=appendInstruction(pre,(narrow || val.equals(s))?"icmp ult i32 "+val+", "+mod:"icmp sge i32 "+val+", 0");
                valid=appendInstruction(pre,"and i1 "+valid+", "+test);
            }
            if (!narrow) {
                String wa=appendInstruction(pre,"zext i32 "+a+" to i64");
                String wb=appendInstruction(pre,"zext i32 "+b+" to i64");
                String wd=appendInstruction(pre,"zext i32 "+mod+" to i64");
                String max=appendInstruction(pre,"sub i64 "+wd+", 1");
                String top=appendInstruction(pre,"mul i64 "+wa+", "+max);
                String worst=appendInstruction(pre,"add i64 "+top+", "+wb);
                String fits=appendInstruction(pre,"icmp ule i64 "+worst+", "+Integer.MAX_VALUE);
                valid=appendInstruction(pre,"and i1 "+valid+", "+fits);
            }
        }
        BasicBlock power=new BasicBlock("p6pow"+nextOptimized++);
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
            power.lines.add("br label %"+l.head.name);
        } else {
            String length=appendInstruction(pre,"sub i32 "+l.limit+", "+start);
            answer=repeatAffine(power,l.before,l.head,length,s,a,b,mod,narrow,bounds);
        }
        l.before.lines.remove(l.before.lines.size()-1);
        l.before.lines.addAll(pre);
        l.before.lines.add("br i1 "+valid+", label %"+power.name+", label %"+fallback.name);
        for (int i=0;i<l.initial.size();i++) {
            String line=l.head.lines.get(i);
            String value=line.startsWith(l.index+" = ")?l.limit:answer;
            l.head.lines.set(i,line+", [ "+value+", %"+power.name+" ]");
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
        String count=optimizedName(),state=optimizedName(),scale=optimizedName(),bias=optimizedName();
        String proposal=applyAffine(power,state,scale,bias,mod,narrow,bounds);
        String low=appendInstruction(power.lines,"and i32 "+count+", 1");
        String take=appendInstruction(power.lines,"icmp ne i32 "+low+", 0");
        String answer=appendInstruction(power.lines,"select i1 "+take+", i32 "+proposal+", i32 "+state);
        String nextScale=applyAffine(power,scale,scale,"0",mod,narrow,bounds);
        String nextBias=applyAffine(power,bias,scale,bias,mod,narrow,bounds);
        String half=appendInstruction(power.lines,"lshr i32 "+count+", 1");
        String more=appendInstruction(power.lines,"icmp ne i32 "+half+", 0");
        power.lines.add("br i1 "+more+", label %"+power.name+", label %"+to.name);
        List<String> dest=List.of(count,state,scale,bias), seed=List.of(length,s,a,b), next=List.of(half,answer,nextScale,nextBias);
        for (int i=0;i<dest.size();i++)
            power.lines.add(i,dest.get(i)+" = phi i32 [ "+seed.get(i)+", %"+from.name+" ], [ "+next.get(i)+", %"+power.name+" ]");
        return answer;
    }

    private void reverseModulo(Map<String,BasicBlock> blocks,Loop l,BasicBlock fallback) {
        Integer end=constant(l.limit);
        if (end==null || end<0) return;
        ModularRecurrence.Plan plan=ModularRecurrence.analyze(l.index,l.initial,l.next,l.instructions(),true);
        if (plan==null || (long)end+plan.width()+1>=plan.limit()) return;
        Integer first=constant(l.start());
        if (first!=null && (first<=end+plan.width() || first>=plan.limit())) return;
        BasicBlock peel=new BasicBlock("p6down"+nextOptimized++), batch=new BasicBlock("p6down"+nextOptimized++);
        List<String> setup=l.before.lines;
        setup.remove(setup.size()-1);
        String enough=appendInstruction(setup,"icmp sgt i32 "+l.start()+", "+(end+plan.width()));
        String cap=appendInstruction(setup,"icmp slt i32 "+l.start()+", "+plan.limit());
        String enter=appendInstruction(setup,"and i1 "+enough+", "+cap);
        setup.add("br i1 "+enter+", label %"+peel.name+", label %"+fallback.name);
        Map<String,String> names=new LinkedHashMap<>(l.initial);
        for (String line:l.instructions()) {
            names.put(line.substring(0,line.indexOf(" = ")),optimizedName());
            peel.lines.add(renameValues(line,names));
        }
        Map<String,String> state=new LinkedHashMap<>(), after=new LinkedHashMap<>();
        Set<String> guarded=new LinkedHashSet<>(plan.guarded());
        for (String key:l.initial.keySet()) {
            state.put(key,optimizedName());
            if (!key.equals(l.index)) guarded.add(names.get(l.next.get(key)));
        }
        String valid=null;
        for (String value:guarded) {
            String small=appendInstruction(peel.lines,"icmp ult i32 "+value+", "+plan.modulus());
            valid=valid==null?small:appendInstruction(peel.lines,"and i1 "+valid+", "+small);
        }
        peel.lines.add("br i1 "+valid+", label %"+batch.name+", label %"+fallback.name);
        for (var output:plan.outputs().entrySet())
            after.put(output.getKey(),emitForm(batch.lines,plan,state,output.getValue(),l.index));
        String next=appendInstruction(batch.lines,"sub i32 "+state.get(l.index)+", "+plan.width());
        after.put(l.index,next);
        String more=appendInstruction(batch.lines,"icmp sge i32 "+next+", "+(end+plan.width()));
        batch.lines.add("br i1 "+more+", label %"+batch.name+", label %"+fallback.name);
        int pos=0;
        for (String key:l.initial.keySet()) {
            String edges="[ "+names.get(l.next.get(key))+", %"+peel.name+" ], [ "+after.get(key)+", %"+batch.name+" ]";
            batch.lines.add(pos,state.get(key)+" = phi i32 "+edges);
            fallback.lines.set(pos,fallback.lines.get(pos)+", "+edges);
            pos++;
        }
        blocks.put(peel.name,peel);
        blocks.put(batch.name,batch);
        widenTransfer(blocks,l,plan,peel,batch,true);
    }

    private void combineModularSteps(Map<String,BasicBlock> blocks, Loop l, BasicBlock fallback,
                                     Map<String,String> fastNames,Map<String,Span> bounds) {
        ModularRecurrence.Plan plan=ModularRecurrence.analyze(l.index,l.initial,l.next,l.instructions());
        if (plan==null) {
            if (composePowers(blocks,l,fallback,bounds)) return;
            expandObservedRecurrence(blocks,l,fallback,fastNames,bounds);
            return;
        }
        Integer end=constant(l.limit);
        int start=constant(l.start());
        if (end!=null && (end>plan.limit() || (long)end-start<plan.width())) return;
        boolean dynamic=false;
        for (String value:l.initial.values()) if (constant(value)==null) dynamic=true;
        if (dynamic && (long)start+plan.width()<plan.limit()
                && (end==null || (long)end-start>plan.width())) {
            BasicBlock peeled=new BasicBlock("p6first"+nextOptimized++);
            Map<String,String> names=new LinkedHashMap<>(l.initial);
            for (String line:l.instructions()) {
                String dst=line.substring(0,line.indexOf(" = "));
                names.put(dst,optimizedName());
                peeled.lines.add(renameValues(line,names));
            }
            Map<String,String> seeded=new LinkedHashMap<>();
            for (String name:l.initial.keySet())
                seeded.put(name,name.equals(l.index) ? Integer.toString(start+1) : names.get(l.next.get(name)));
            ModularRecurrence.Plan shifted=ModularRecurrence.analyze(l.index,seeded,l.next,l.instructions());
            if (shifted!=null) {
                List<String> before=l.before.lines;
                before.remove(before.size()-1);
                String enough=appendInstruction(before,"icmp sge i32 "+l.limit+", "+(start+1+plan.width()));
                before.add("br i1 "+enough+", label %"+peeled.name+", label %"+fallback.name);
                int pos=0;
                for (String value:seeded.values()) {
                    fallback.lines.set(pos,fallback.lines.get(pos)+", [ "+value+", %"+peeled.name+" ]");
                    pos++;
                }
                peeled.lines.add("br label %"+fallback.name);
                blocks.put(peeled.name,peeled);
                l=new Loop(peeled,l.head,l.body,seeded,l.next,l.index,l.limit);
                start++;
                plan=shifted;
            }
        }
        List<String> setup=l.before.lines;
        setup.remove(setup.size()-1);
        String enter=appendInstruction(setup,"icmp sge i32 "+l.limit+", "+(start+plan.width()));
        if (plan.limit()<Integer.MAX_VALUE) {
            String safe=appendInstruction(setup,"icmp sle i32 "+l.limit+", "+plan.limit());
            enter=appendInstruction(setup,"and i1 "+enter+", "+safe);
        }
        for (String external:plan.guarded()) {
            String small=appendInstruction(setup,"icmp ult i32 "+external+", "+plan.modulus());
            enter=appendInstruction(setup,"and i1 "+enter+", "+small);
        }
        BasicBlock batch=new BasicBlock("p6mod"+nextOptimized++);
        Map<String,String> state=new LinkedHashMap<>(), after=new LinkedHashMap<>();
        for (String name:l.initial.keySet()) state.put(name,optimizedName());
        for (var output:plan.outputs().entrySet())
            after.put(output.getKey(),emitForm(batch.lines,plan,state,output.getValue(),l.index));
        String next=appendInstruction(batch.lines,"add i32 "+state.get(l.index)+", "+plan.width());
        after.put(l.index,next);
        finishBatch(blocks,l,fallback,fastNames,batch,enter,plan.width(),state,after);
        widenTransfer(blocks,l,plan,l.before,batch,false);
    }

    private void widenTransfer(Map<String,BasicBlock> blocks,Loop l,ModularRecurrence.Plan plan,
                               BasicBlock from,BasicBlock batch,boolean reverse) {
        int origin=constant(reverse?l.limit:l.start());
        Integer stop=constant(reverse?l.start():l.limit);
        long extent=257L*plan.width();
        if (origin+extent>=plan.limit() || (stop!=null && (long)stop-origin<extent)) return;
        ModularRecurrence.Plan wide=plan;
        for (int i=0;i<8;i++) wide=wide.doubled(l.index,reverse);
        BasicBlock gate=new BasicBlock("p6route"+nextOptimized++), loop=new BasicBlock("p6wide"+nextOptimized++);
        Map<String,String> seeds=new LinkedHashMap<>(), state=new LinkedHashMap<>(), next=new LinkedHashMap<>();
        int pos=0;
        for (String name:l.initial.keySet()) {
            seeds.put(name,edgeValue(batch.lines.get(pos++),from.name));
            state.put(name,optimizedName());
        }
        String limit=reverse?Long.toString(origin+extent):appendInstruction(gate.lines,"sub i32 "+l.limit+", "+extent);
        String test=reverse?"icmp sge i32 ":"icmp sle i32 ";
        String enter=appendInstruction(gate.lines,test+seeds.get(l.index)+", "+limit);
        String edge=", label %"+loop.name+", label %"+batch.name;
        gate.lines.add("br i1 "+enter+edge);
        for (var row:wide.outputs().entrySet())
            next.put(row.getKey(),emitForm(loop.lines,wide,state,row.getValue(),l.index));
        String iv=appendInstruction(loop.lines,(reverse?"sub":"add")+" i32 "+state.get(l.index)+", "+wide.width());
        next.put(l.index,iv);
        String again=appendInstruction(loop.lines,test+iv+", "+limit);
        loop.lines.add("br i1 "+again+edge);
        pos=0;
        for (String name:l.initial.keySet()) {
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
        List<String> setup=l.before.lines;
        String last=appendInstruction(setup,"sub i32 "+l.limit+", "+width);
        setup.add(enter==null ? "br label %"+batch.name : "br i1 "+enter+", label %"+batch.name+", label %"+fallback.name);
        String next=after.get(l.index);
        String repeat=appendInstruction(batch.lines,"icmp sle i32 "+next+", "+last);
        batch.lines.add("br i1 "+repeat+", label %"+batch.name+", label %"+fallback.name);
        int pos=0;
        for (String name:l.initial.keySet()) {
            String incoming=", [ "+after.get(name)+", %"+batch.name+" ]";
            batch.lines.add(pos,state.get(name)+" = phi i32 [ "+l.initial.get(name)+", %"+l.before.name+" ]"+incoming);
            String original=fallback.lines.get(pos);
            if (!original.startsWith(fastNames.get(name)+" = phi ")) throw new IllegalStateException();
            fallback.lines.set(pos,original+incoming);
            pos++;
        }
        blocks.put(batch.name,batch);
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
        Integer first=constant(l.start()), end=constant(l.limit);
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
        indices.put(l.index,0L);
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
            if (!g.matches() || locals.contains(g.group(3)) || l.initial.containsKey(g.group(3))) continue;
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

    private Map<String,Span> inductionRanges(Loop l,Set<String> guarded) {
        return inductionRanges(l,guarded,Map.of());
    }

    private int possibleMax(Loop l,Map<String,String> expr,String value,Set<String> visiting,int depth) {
        if (depth>8 || value==null) return -1;
        if (visiting.contains(value)) return 0;
        if (l.next.containsKey(value)) {
            if (value.equals(l.index)) return -1;
            visiting.add(value);
            int max=possibleMax(l,expr,l.next.get(value),visiting,depth+1);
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

    private Map<String,Span> inductionRanges(Loop l,Set<String> guarded,Map<String,Span> proven) {
        return inductionRanges(l,guarded,proven,null);
    }

    private Map<String,Span> inductionRanges(Loop l,Set<String> guarded,Map<String,Span> proven,Span bodyIndex) {
        Map<String,Span> ranges=new LinkedHashMap<>(), defs=new LinkedHashMap<>();
        Map<String,String> expr=new LinkedHashMap<>();
        for (String line:l.instructions()) {
            int eq=line.indexOf(" = ");
            if (eq>=0) expr.put(line.substring(0,eq),line.substring(eq+3));
        }
        for (String key:l.initial.keySet()) {
            if (key.equals(l.index)) continue;
            int max=possibleMax(l,expr,key,new HashSet<>(),0);
            if (max<0 && expr.getOrDefault(l.next.get(key),"").startsWith("select i1 ")) {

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
            Integer seed=constant(l.initial.get(key));
            if (seed!=null && seed<0) continue;
            if (seed!=null) max=Math.max(max,seed);
            if (seed==null && !l.initial.get(key).startsWith("%")) continue;
            ranges.put(key,new Span(0,max));
        }
        while (!ranges.isEmpty()) {
            defs.clear();
            defs.putAll(ranges);
            defs.putAll(proven);
            Integer start=constant(l.start()), end=constant(l.limit);
            if (bodyIndex!=null) defs.put(l.index,bodyIndex);
            else if (start!=null && start>=0) defs.put(l.index,new Span(0,end==null || end<=0?Integer.MAX_VALUE-1L:end-1L));
            expr.forEach((name,rhs)->defs.put(name,proven.getOrDefault(name,
                    rhs.startsWith("select i1 ")?selectedRange(defs,expr,rhs,4):Span.infer(defs,rhs))));
            boolean dropped=ranges.entrySet().removeIf(e->{
                Span r=Span.get(defs,l.next.get(e.getKey()));
                return r.lo<0 || r.hi>e.getValue().hi;
            });
            if (!dropped) break;
        }
        for (String key:ranges.keySet())
            if (constant(l.initial.get(key))==null) guarded.add(key);
        return ranges;
    }

    private Map<String,Span> specializeRanges(Loop l,BasicBlock fast,BasicBlock batch,Map<String,String> fastNames,
                                  Map<String,Span> bounds,Span bodyIndex) {
        if (!terminator(l.before).equals("br label %"+fast.name)) return Map.of();
        Set<String> guarded=new LinkedHashSet<>();
        Map<String,Span> ranges=inductionRanges(l,guarded,Map.of(),bodyIndex);
        Map<String,Span> inputs=new LinkedHashMap<>();
        if (ranges.isEmpty() && l.instructions().size()<=32
                && l.instructions().stream().anyMatch(line->line.contains(" = srem "))) {
            Set<String> local=new HashSet<>(l.initial.keySet());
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
            List<String> check=l.before.lines;
            check.remove(check.size()-1);
            String valid=null;

            Map<String,String> copies=new LinkedHashMap<>();
            for (var e:inputs.entrySet()) {
                String copy=appendInstruction(check,"and i32 "+e.getKey()+", "+e.getValue().hi);
                copies.put(e.getKey(),copy);
                bounds.put(copy,e.getValue());
                String small=appendInstruction(check,"icmp eq i32 "+copy+", "+e.getKey());
                valid=valid==null?small:appendInstruction(check,"and i1 "+valid+", "+small);
            }
            if (!copies.isEmpty()) batch.lines.replaceAll(s->renameValues(s,copies));
            for (String key:guarded) {
                String small=appendInstruction(check,"icmp ule i32 "+l.initial.get(key)+", "+ranges.get(key).hi);
                valid=valid==null?small:appendInstruction(check,"and i1 "+valid+", "+small);
            }
            check.add("br i1 "+valid+", label %"+fast.name+", label %"+l.head.name);
            for (int i=0;i<l.head.lines.size();i++) {
                String line=l.head.lines.get(i);
                if (!line.contains(" = phi i32 ")) break;
                String key=line.substring(0,line.indexOf(" = "));
                l.head.lines.set(i,line+", [ "+l.initial.get(key)+", %"+l.before.name+" ]");
            }
        }
        for (var entry:ranges.entrySet()) {
            bounds.put(fastNames.get(entry.getKey()),entry.getValue());
            if (!checked) bounds.put(entry.getKey(),entry.getValue());
        }
        if (guarded.isEmpty() || !inputs.isEmpty()) return Map.of();

        return ranges;
    }

    private void retryRanges(Map<String,BasicBlock> blocks,Loop l,BasicBlock fast,Map<String,String> wide,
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
        BasicBlock pre=new BasicBlock("p6again"+nextOptimized++);
        BasicBlock step=new BasicBlock("p6warmup"+nextOptimized++);
        BasicBlock check=new BasicBlock("p6recheck"+nextOptimized++);
        List<String> code=l.before().lines;
        code.set(code.size()-1,edge.substring(0,edge.length()-fallback.length())+", label %"+pre.name);
        String enough=appendInstruction(pre.lines,"icmp sge i32 "+l.limit()+", "+(prefix+width));
        pre.lines.add("br i1 "+enough+", label %"+step.name+", label %"+l.head().name);
        Map<String,String> names=new LinkedHashMap<>();
        names.put(l.condition(),"true");
        for (String key:l.initial().keySet()) names.put(key,optimizedName());
        for (String line:l.instructions()) names.put(line.substring(0,line.indexOf(" = ")),optimizedName());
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
                String ok=appendInstruction(check.lines,"icmp ule i32 "+current+", "+ranges.get(key).hi);
                valid=valid==null?ok:appendInstruction(check.lines,"and i1 "+valid+", "+ok);
            }
        }
        for (String line:l.instructions()) step.lines.add(renameValues(line,names));
        String j=renameValues(l.next().get(l.index()),names);
        String again=appendInstruction(step.lines,"icmp ult i32 "+j+", "+prefix);
        step.lines.add("br i1 "+again+", label %"+step.name+", label %"+check.name);
        check.lines.add("br i1 "+valid+", label %"+fast.name+", label %"+l.head().name);
        for (BasicBlock b:List.of(pre,step,check)) blocks.put(b.name,b);
    }

    private void normalizeLoopTests(Map<String,BasicBlock> blocks) {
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
            String test=appendInstruction(block.lines,"icmp "+inverse.get(cmp.group(1))+" i32 "+cmp.group(2)+", "+cmp.group(3));
            block.lines.add("br i1 "+test+", label %"+back.name+", label %"+branch.group(2));
        }
    }

    private void peelDivisorLoops(Map<String,BasicBlock> blocks) {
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
                BasicBlock check=new BasicBlock("p6check"+nextOptimized++), run=new BasicBlock("p6try"+nextOptimized++);
                prefix.put(check.name,check);
                prefix.put(run.name,run);
                Map<String,String> names=new LinkedHashMap<>();
                names.put(index,Integer.toString(value));
                names.put("%"+body.name,"%"+run.name);
                names.put("%"+latch.name,"%"+head.name);
                for (String dest:local) if (!dest.equals(index) && !dest.equals(back)) names.put(dest,optimizedName());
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
                divisors.attach(prefix,previous,head,stop,index,value,step,local,before,inside,stop==a);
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

    private void peelGuaranteedPrefix(Map<String,BasicBlock> blocks,Loop l,String predicate,Map<String,Span> bounds) {
        StatePrefix.Plan plan=StatePrefix.analyze(l,predicate);
        if (plan==null) return;
        Map<String,String> current=new LinkedHashMap<>(l.initial);
        List<String> code=new ArrayList<>();
        BasicBlock group=null;
        if (plan.varying()!=null) {
            group=new BasicBlock("p6prefix"+nextOptimized++);
            String value=current.get(plan.varying());
            List<String> pre=l.before.lines;
            pre.remove(pre.size()-1);
            String test=appendInstruction(pre,"sub i32 "+value+", "+plan.min());
            String fits=appendInstruction(pre,"icmp ule i32 "+test+", "+(plan.max()-plan.min()));
            pre.add("br i1 "+fits+", label %"+group.name+", label %"+l.head.name);
            String copy=appendInstruction(code,"and i32 "+value+", "+plan.max());
            bounds.put(copy,new Span(plan.min(),plan.max()));
            current.put(plan.varying(),copy);
        }
        for (int i=0;i<plan.count();i++) {
            Map<String,String> names=new LinkedHashMap<>(current);
            names.put(l.condition(),"true");
            for (String line:l.instructions()) {
                int eq=line.indexOf(" = ");
                if (eq>=0) {
                    String name=line.substring(0,eq), fresh=optimizedName();
                    names.put(name,fresh);
                    if (privateLoads.containsKey(name)) bounds.put(fresh,privateLoads.get(name));
                }
                code.add(renameValues(line,names));
            }
            for (String name:l.initial.keySet()) current.put(name,renameValues(l.next.get(name),names));
        }
        if (group==null) l.before.lines.addAll(l.before.lines.size()-1,code);
        else {
            group.lines.addAll(code);
            group.lines.add("br label %"+l.head.name);
            blocks.put(group.name,group);
        }
        for (int j=0;j<l.initial.size();j++) {
            String line=l.head.lines.get(j);
            String name=line.substring(0,line.indexOf(" = "));
            String edge=", %"+l.before.name+" ]";
            l.head.lines.set(j,group==null?line.replace("[ "+l.initial.get(name)+edge,"[ "+current.get(name)+edge)
                    :line+", [ "+current.get(name)+", %"+group.name+" ]");
        }
        if (group!=null) rebuildPredecessors(blocks);
    }

    private void forwardNeighbor(Map<String,BasicBlock> blocks,Loop l,String predicate,int step,
                                 Set<String> locals) {
        if (l.start().equals("undef") || l.limit.equals("undef")) return;
        record Access(String base,String type,int offset) {}
        Map<String,Integer> offsets=new LinkedHashMap<>();
        offsets.put(l.index,0);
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
                    && !l.initial.containsKey(g.group(3)) && offsets.containsKey(g.group(4))) {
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
        List<String> pre=l.before.lines;
        String end=pre.remove(pre.size()-1);
        String pos=l.start();
        if (delta!=0) pos=appendInstruction(pre,"add i32 "+pos+", "+delta);
        String ptr=appendInstruction(pre,"getelementptr "+written.type+", ptr "+written.base+", i32 0, i32 "+pos);
        if (!l.body.name.equals(firstSuccessor(l.head,l.before))) {

            String safe=optimizedName();
            List<String> entry=blocks.get("entry").lines;
            entry.add(0,"store i32 0, ptr "+safe);
            entry.add(0,safe+" = alloca i32");
            String take=appendInstruction(pre,"icmp "+predicate+" i32 "+l.start()+", "+l.limit);
            ptr=appendInstruction(pre,"select i1 "+take+", ptr "+ptr+", ptr "+safe);
        }
        String first=appendInstruction(pre,"load i32, ptr "+ptr);
        pre.add(end);
        l.body.lines.removeIf(line->line.startsWith(previous+" = "));
        int i=l.initial.size();
        l.head.lines.add(i,previous+" = phi i32 [ "+first+", %"+l.before.name+" ], [ "+stored+", %"+l.body.name+" ]");
        l.initial.put(previous,first);
        l.next.put(previous,stored);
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
        for (String line:l.body.lines) {
            int at=line.indexOf(" = ");
            String dest=at<0?"":line.substring(0,at);
            if (removed.contains(dest)) continue;
            if (dest.equals(state)) {
                String sum=terms.get(0);
                for (int i=1;i<terms.size();i++) {
                    sum=appendInstruction(out,"add i32 "+sum+", "+terms.get(i));
                    locals.add(sum);
                }
                line=dest+" = add i32 "+sum+", "+previous;
            }
            out.add(line);
        }
        locals.removeAll(removed);
        l.body.lines=out;
    }

    private boolean shortRemainder(BasicBlock body) {
        if (body.lines.stream().noneMatch(s->s.contains(" = srem "))) return false;
        Map<String,Span> values=new LinkedHashMap<>(privateLoads);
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

    private record OffsetLoad(String load,String op,String offset,boolean right) {
        Span at(Span range,Integer first) {
            if (range==null || first==null) return null;
            if (op.equals("add")) return Span.of(range.lo+first,range.hi+first);
            return right?Span.of(first-range.hi,first-range.lo):Span.of(range.lo-first,range.hi-first);
        }
    }

    private OffsetLoad adjustedLoad(Loop l,Winner w) {
        if (l.instructions().size()!=7) return null;
        for (String line:l.instructions()) {
            if (!line.startsWith(w.candidate+" = ")) continue;
            Matcher op=BINARY.matcher(line.substring(w.candidate.length()+3));
            if (!op.matches() || !(op.group(1).equals("add") || op.group(1).equals("sub"))) return null;
            for (int j=2;j<=3;j++) {
                String v=op.group(j),d=op.group(5-j);
                if (!d.equals(l.index) && constant(d)==null) continue;
                for (String def:l.instructions()) {
                    Matcher r=READ32.matcher(def);
                    if (r.matches() && r.group(1).equals(v)) return new OffsetLoad(v,op.group(1),d,j==3);
                }
            }
        }
        return null;
    }

    Span loadRange(String v) { return Span.get(privateLoads,v); }

    boolean firstWins(Loop l,Winner winner) {
        Integer seed=constant(l.initial().get(winner.value()));
        Span domain=privateLoads.get(winner.candidate());
        if (seed!=null && domain==null) {
            OffsetLoad adj=adjustedLoad(l,winner);

            if (adj!=null) domain=adj.at(privateLoads.get(adj.load),
                    constant(adj.offset.equals(l.index)?l.start():adj.offset));
        }
        if (seed==null || domain==null) return false;
        if (winner.predicate().equals("slt"))
            return winner.last()?domain.hi()<=seed:domain.hi()<seed;
        return winner.last()?domain.lo()>=seed:domain.lo()>seed;
    }

    void forwardWinner(Loop l,Winner winner,BasicBlock exit,boolean firstWins) {
        OffsetLoad adj=adjustedLoad(l,winner);
        if (adj!=null && !firstWins) return;
        if ((adj==null && l.instructions().size()!=6) || exit==null || exit.predecessors.size()!=1
                || !exit.predecessors.contains(l.head())) return;
        String gep=null,ptr=null;
        for (String s:l.instructions()) {
            Matcher ld=READ32.matcher(s);
            if (ld.matches() && ld.group(1).equals(adj==null?winner.candidate():adj.load)) ptr=ld.group(2);
            if (s.contains(" = getelementptr [")) gep=s;
            if (s.startsWith("store ") || s.contains("call ")) return;
        }
        if (ptr==null || gep==null || !gep.startsWith(ptr+" = ")) return;
        Matcher g=ARRAY_GEP.matcher(gep.substring(ptr.length()+3));
        if (!g.matches() || !g.group(3).equals(l.index())) return;
        String root=g.group(2);
        Integer initial=constant(l.initial().get(winner.position()));
        if (!firstWins && (initial==null || initial<0 || initial>=scans.sentinel.capacity(root))) return;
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

                String d=adj.offset.equals(l.index)?winner.position():adj.offset;
                String undo=adj.op.equals("add")?"sub i32 "+v+", "+d:
                        adj.right?"sub i32 "+d+", "+v:"add i32 "+v+", "+d;
                v=appendInstruction(code,undo);
            }
            if (!firstWins) {
                String slot=appendInstruction(code,prefix+initial);
                String x=appendInstruction(code,"load i32, ptr "+slot);
                String old=appendInstruction(code,"freeze i32 "+x);
                String same=appendInstruction(code,"icmp eq i32 "+winner.position()+", "+initial);
                v=appendInstruction(code,"select i1 "+same+", i32 "+old+", i32 "+v);
            }
            code.add(ld.group(1)+" = add i32 "+v+", 0");
            exit.lines.remove(i);
            exit.lines.addAll(i,code);
            return;
        }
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
                shifts.put(line.substring(0,at),Span.of(range.lo+offset,range.hi+offset));
            } else if (m.group(1).equals("srem") && shifts.containsKey(x)
                    && shifts.get(x).magnitude()<2*Math.abs((long)k)) return true;
        }
        return false;
    }

    private void transformLoops(Map<String, BasicBlock> blocks, Map<String,Span> bounds, boolean sink) {
        rebuildPredecessors(blocks);
        SmallLoops small=new SmallLoops(this);
        WinnerReuse winners=new WinnerReuse(this);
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
            if (initial.containsKey(limit)) {
                if (!sink) peelGuaranteedPrefix(blocks,new Loop(preheader,header,body,initial,next,induction,limit),predicate,bounds);
                continue;
            }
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
                        && new SparseResult(this).apply(blocks,new Loop(preheader,header,body,initial,next,induction,limit),
                                blocks.get(branch.group(3)),step,predicate.endsWith("e"),bodyDefinitions))
                    rebuildPredecessors(blocks);
                else if (!dynamic && start!=null && initial.size()==1)
                    new RepeatCells(this).apply(blocks,new Loop(preheader,header,body,initial,next,induction,limit),
                            blocks.get(branch.group(3)),step,predicate.endsWith("e"));
                continue;
            }
            if (!dynamic && start!=null && step!=0 && initial.size()==2
                    && new IncrementalFold(this,new Loop(preheader,header,body,initial,next,induction,limit))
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
                    predicate.equals("sle") || predicate.equals("sge"),branch.group(3),privateLoads,bounds)) {
                rebuildPredecessors(blocks);
                continue;
            }
            boolean counted=step==1 && predicate.equals("slt") && start!=null && start>=0;
            Span progress=fixedProgression(start,constant(limit),step,predicate.equals("sle") || predicate.equals("sge"));
            if (progress!=null && !smallShiftedRemainder(body,induction,progress)) progress=null;
            if (progress==null && counted) progress=Span.COUNT;
            if (progress!=null) bounds.put(induction,progress);
            if (step==2 && increasing) {
                Loop pairs=new Loop(preheader,header,body,initial,next,induction,limit);
                if (new PairStream(this,pairs).emit(blocks,predicate.equals("sle"))) {
                    rebuildPredecessors(blocks);
                    continue;
                }
            }
            if ((step==1 && increasing) || (step==-1 && decreasing)) {
                Loop loop = new Loop(preheader, header, body, initial, next, induction, limit);
                boolean inclusive=predicate.equals("sle") || predicate.equals("sge");
                if ((step==1 && !inclusive && closeLinearLoop(blocks, loop)) || vectorize(blocks,loop,inclusive,step<0)
                        || vectorizeChain(blocks,loop,inclusive,step<0)
                        || (step==1 && !inclusive && new CyclicAccess(this).split(blocks,loop))) {
                    rebuildPredecessors(blocks);
                    continue;
                }
                Integer trips=constant(limit);
                if (step==1 && !inclusive && start!=null && start==0 && trips!=null)
                    MemoryFlow.appendStore(blocks,loop,discardSlots,trips);
                forwardNeighbor(blocks,loop,predicate,step,bodyDefinitions);
            }
            BasicBlock fastHeader = new BasicBlock("p6u" + nextOptimized++);
            BasicBlock fastBody = new BasicBlock("p6u" + nextOptimized++);
            Map<String, String> fastNames = new LinkedHashMap<>();
            for (String name : initial.keySet()) {
                String group=optimizedName();
                fastNames.put(name,group);

                Span range=privateLoads.get(name);
                if (range!=null && shortRemainder(body)) bounds.put(group,range.union(new Span(0,0)));
            }
            Map<String, String> state = new LinkedHashMap<>(fastNames);
            Map<String,String> strides = indexStrides(body,induction,initial.keySet(),bodyDefinitions);
            Map<String,LaneAddress> streams=laneAddresses(new Loop(preheader,header,body,initial,next,induction,limit),
                    step,predicate,bodyDefinitions);
            Map<Stream,Map<Long,String>> lanes=new LinkedHashMap<>();
            Map<String,String> bases = new LinkedHashMap<>();
            int factor = !strides.isEmpty() && body.lines.size()<=16 ? 8 : 4;
            List<String> setup=new ArrayList<>();
            String[] offsets=new String[factor];
            String groupStep=null;
            if (dynamic) {
                if (strides.isEmpty()) continue;

                offsets[1]=appendInstruction(setup,"sext i32 "+stride+" to i64");
                for (int k=2;k<factor;k++)
                    offsets[k]=appendInstruction(setup,"mul i64 "+offsets[1]+", "+k);
                groupStep=appendInstruction(setup,"mul i32 "+stride+", "+factor);
            }
            for (int iteration = 0; iteration < factor; iteration++) {
                if (progress!=null) bounds.put(state.get(induction),progress);
                Map<String, String> names = new LinkedHashMap<>(state);
                names.put(branch.group(1), "true");
                for (String line : body.lines) {
                    int equals = line.indexOf(" = ");
                    if (equals >= 0) names.put(line.substring(0, equals), optimizedName());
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
                    if (privateLoads.containsKey(dest)) bounds.put(names.get(dest),privateLoads.get(dest));
                    fastBody.lines.add(renameValues(line, names));
                }
                state = new LinkedHashMap<>();
                for (String name : initial.keySet()) state.put(name, renameValues(next.get(name), names));
            }
            fastBody.lines.add("br label %" + fastHeader.name);
            for (String name : initial.keySet()) fastHeader.lines.add(fastNames.get(name) + " = phi i32 [ "
                    + initial.get(name) + ", %" + preheader.name + " ], [ " + state.get(name) + ", %" + fastBody.name + " ]");
            String wideIndex = appendInstruction(fastHeader.lines, "sext i32 " + fastNames.get(induction) + " to i64");
            String distance=Long.toString((long)(factor-1)*step), direction=null;
            if (dynamic) {
                distance=offsets[factor-1];
                direction=appendInstruction(setup,"icmp "+(increasing?"sgt":"slt")+" i32 "+stride+", 0");
                preheader.lines.addAll(preheader.lines.size()-1,setup);
            }
            String finalIndex = appendInstruction(fastHeader.lines, "add i64 " + wideIndex + ", " + distance);
            String wideLimit = appendInstruction(fastHeader.lines, "sext i32 " + limit + " to i64");
            String guard = appendInstruction(fastHeader.lines, "icmp " + predicate + " i64 " + finalIndex + ", " + wideLimit);
            if (dynamic) guard=appendInstruction(fastHeader.lines,"and i1 "+direction+", "+guard);
            fastHeader.lines.add("br i1 " + guard + ", label %" + fastBody.name + ", label %" + header.name);
            preheader.lines.set(preheader.lines.size() - 1, "br label %" + fastHeader.name);
            lowerInvariantDivision(preheader,fastHeader,fastBody);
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
                if (new PhaseBatch(this,l).emit(blocks,fastHeader)) {
                    rebuildPredecessors(blocks);
                    continue;
                }
                if (!new CycleReduction(this).run(blocks,l,fastHeader)
                        && !deferRemainder(blocks,l,fastHeader,fastBody,factor,fastNames,false,false))
                    combineModularSteps(blocks,l,fastHeader,fastNames,bounds);
                Map<String,Span> retry=specializeRanges(l,fastHeader,fastBody,fastNames,bounds,null);
                new OrbitReduction(this).run(blocks,l,fastHeader);
                PeriodicMap.tryFold(this,blocks,l);
                retryRanges(blocks,l,fastHeader,fastNames,retry,factor);
            } else if (step==-1 && decreasing) {
                Loop l=new Loop(preheader,header,body,initial,next,induction,limit);
                if (!deferRemainder(blocks,l,fastHeader,fastBody,factor,fastNames,true,predicate.equals("sge"))
                        && predicate.equals("sgt")) reverseModulo(blocks,l,fastHeader);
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
                specializeRanges(l,fastHeader,fastBody,fastNames,bounds,iv);
            }
            rebuildPredecessors(blocks);
        }
    }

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
        String less=appendInstruction(code,"icmp slt i32 "+x+", "+y);
        for (var item:changes.entrySet()) {
            String k=item.getKey(), start=initial.get(k);
            boolean low=item.getValue().predicate.equals("slt");
            String value;
            if (k.equals(a) || k.equals(b)) value=k.equals(a)?y:x;
            else {
                String distance=appendInstruction(code,"sub i32 "+(low?y:x)+", "+(low?x:y));
                OrderedUpdate u=item.getValue();
                String increment=initial.getOrDefault(u.active,u.active);
                String delta=appendInstruction(code,"mul i32 "+distance+", "+increment);
                value=appendInstruction(code,u.op+" i32 "+start+", "+delta);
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
        String lt=appendInstruction(code,"icmp slt i32 "+x+", "+y);
        String gap=appendInstruction(code,"sub i32 "+y+", "+x);
        String neg=appendInstruction(code,"sub i32 "+x+", "+y);
        String distance=appendInstruction(code,"select i1 "+lt+", i32 "+gap+", i32 "+neg);
        Map<String,String> strides=new LinkedHashMap<>();
        for (String key:List.of(a,b)) {
            OrderedUpdate u=changes.get(key);
            boolean upward=key.equals(a)==u.predicate.equals("slt");
            String delta=renameValues(u.active,names);
            if (upward!=u.op.equals("add")) delta=appendInstruction(code,"sub i32 0, "+delta);
            strides.put(u.predicate,delta);
        }
        String low=strides.get("slt"), high=strides.get("sgt");
        String stride=low.equals(high)?low:appendInstruction(code,"select i1 "+lt+", i32 "+low+", i32 "+high);

        String safe=appendInstruction(code,"icmp sgt i32 "+stride+", 0");
        String den=appendInstruction(code,"select i1 "+safe+", i32 "+stride+", i32 -1");
        String prev=appendInstruction(code,"sub i32 "+distance+", 1");
        String extra=appendInstruction(code,"udiv i32 "+prev+", "+den);
        return appendInstruction(code,"add i32 "+extra+", 1");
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
            String fresh=optimizedName();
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
            for (var def:defs.entrySet()) names.put(def.getKey(),appendInstruction(code,renameValues(def.getValue(),names)));
            for (var entry:changes.entrySet()) {
                OrderedUpdate u=entry.getValue();
                String key=entry.getKey(), initial=names.get(key);
                String cond=appendInstruction(code,"icmp "+u.predicate+" i32 "+names.get(a)+", "+names.get(b));
                String active=renameValues(u.active,names);
                if (scale!=null) active=appendInstruction(code,"mul i32 "+active+", "+scale);
                if (u.op!=null) active=appendInstruction(code,u.op+" i32 "+initial+", "+active);
                String value=appendInstruction(code,"select i1 "+cond+", i32 "+active+", i32 "+initial);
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
            String name=phi.substring(0,phi.indexOf(" = ")), value=updates.get(name), start=optimizedName();
            names.put(name,start);
            String rhs=phi.substring(name.length());
            if (!name.equals(state)) rhs=rhs.replace("[ "+value+", %"+body.name+" ]","[ "+name+", %"+body.name+" ]");
            out.add(start+rhs);
        }
        names.put(first,optimizedName());
        String active=optimizedName();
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
        String input=optimizedName();
        List<String> code=new ArrayList<>();
        code.add(input+phi.substring(phi.indexOf(" = ")));
        for (int j=1;j<4;j++) {
            Map<String,String> names=new LinkedHashMap<>();
            names.put(state,input);
            for (String s:transfer) {
                names.put(s.substring(0,s.indexOf(" = ")),optimizedName());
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
        if (leading) m.put(next,appendInstruction(lines,renameValues(change,m)));
        return appendInstruction(lines,renameValues(condition,m));
    }

    private boolean foldGuardedStore(Map<String,BasicBlock> blocks,BasicBlock head) {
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
        String cursor=optimizedName();
        BasicBlock end=new BasicBlock("p6restore"+nextOptimized++);
        before.lines.remove(n-1);
        String initOK=transferGuard(before.lines,predicate,index,next,change,leading,initial);
        BasicBlock first=new BasicBlock("p6initial"+nextOptimized++);
        BasicBlock begin=new BasicBlock("p6commit"+nextOptimized++);
        before.lines.add("br i1 "+initOK+", label %"+first.name+", label %"+exit.name);
        Map<String,String> clone=new LinkedHashMap<>();
        clone.put(index,initial);
        for (String line:code.subList(0,4)) {
            clone.put(line.split(" = ",2)[0],optimizedName());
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
        String ptr=appendInstruction(end.lines,renameValues(to[1],Map.of(index,position)));
        end.lines.add("store i32 "+last.group(1)+", ptr "+ptr);
        end.lines.add("br label %"+exit.name);
        exit.lines.remove(1);
        exit.lines.add(0,index+" = phi i32 [ "+initial+", %"+before.name+" ], [ "+initial+", %"+first.name+" ], [ "+position+", %"+end.name+" ]");
        blocks.remove(body.name);
        for (BasicBlock q:List.of(first,begin,end)) blocks.put(q.name,q);
        new ShiftBatch(this).apply(blocks,begin,head,predicate,change,from[1],compare,index,next,load.group(1),start);
        return true;
    }

    private final class LoopResults {
        private int room=32768;
        private final Map<String,BasicBlock> graph;
        LoopResults(Map<String,BasicBlock> blocks) {
            graph=blocks;
            for (BasicBlock b:blocks.values()) for (String line:b.lines)
                if (line.contains(" = call ") && !line.contains(" @read(") && !line.contains(" @write(")
                        && !line.contains(" @llvm.")) room=0;
        }
        private BasicBlock single(BasicBlock b) {
            return b.predecessors.size()==1?b.predecessors.get(0):null;
        }
        private BasicBlock other(BasicBlock b,BasicBlock known) {
            if (b.predecessors.size()!=2 || !b.predecessors.contains(known)) return null;
            return b.predecessors.get(0)==known?b.predecessors.get(1):b.predecessors.get(0);
        }
        private Set<String> definitions(List<BasicBlock> blocks) {
            Set<String> names=new HashSet<>();
            for (BasicBlock b:blocks) for (String line:b.lines) {
                int at=line.indexOf(" = ");
                if (at>0) names.add(line.substring(0,at));
            }
            return names;
        }
        private String ptr(List<String> lines,String table,String type,String row,int col) {
            return appendInstruction(lines,"getelementptr "+type+", ptr "+table+", i32 0, i32 "+row+", i32 "+col);
        }

        private List<String> path(BasicBlock body,String cursor,String next) {
            List<String> steps=new ArrayList<>(body.lines.subList(0,body.lines.size()-1));
            if (steps.size()>5) return List.of();
            Set<String> known=new HashSet<>(Set.of(cursor));
            for (String line:steps) {
                int at=line.indexOf(" = ");
                if (at<=0) return List.of();
                String rhs=line.substring(at+3);
                Matcher op=BINARY.matcher(rhs);
                if (!COMPARE.matcher(rhs).matches() && !CHOICE.matcher(rhs).matches()
                        && !(op.matches() && Set.of("add","sub","mul").contains(op.group(1)))) return List.of();
                Matcher use=REGISTER.matcher(rhs);
                while (use.find()) if (!known.contains(use.group())) return List.of();
                known.add(line.substring(0,at));
            }
            return known.contains(next)?steps:List.of();
        }
        boolean reuse(BasicBlock head) {
            if (room<1 || head.predecessors.size()!=2 || head.lines.size()<4) return false;
            BasicBlock test=head;
            if (head.lines.size()==4 && terminator(head).startsWith("br label %")) {
                test=graph.get(terminator(head).substring(10));
                if (test==head || test.lines.size()!=2 || single(test)!=head
                        || test.lines.get(0).contains(" = phi ")) return false;
            }
            Matcher branch=COND.matcher(terminator(test));
            if (!branch.matches()) return false;
            BasicBlock body=graph.get(branch.group(2)), after=graph.get(branch.group(3));
            BasicBlock before=other(head,body);
            if (before==null || single(body)!=test || single(after)!=test || body.lines.size()>16 ||
                    !terminator(body).equals("br label %"+head.name) ||
                    !terminator(before).equals("br label %"+head.name) ||
                    after.lines.get(0).contains(" = phi ")) return false;
            BasicBlock top=single(before);
            if (top==null || !terminator(after).equals("br label %"+top.name)) return false;
            BasicBlock init=other(top,after);
            if (init==null || !terminator(init).equals("br label %"+top.name)
                    || new HashSet<>(List.of(init,top,before,head,body,after)).size()!=6) return false;
            Matcher outer=COND.matcher(terminator(top));
            if (!outer.matches() || !outer.group(2).equals(before.name) || outer.group(3).equals(before.name)) return false;
            List<BasicBlock> inner=head==test?List.of(head,body):List.of(head,test,body);
            if (head!=test && List.of(before,body,after,init,top).contains(test)) return false;
            List<BasicBlock> surrounding=List.of(top,before,after);

            for (BasicBlock b:List.of(top,before,head,test,body,after)) for (String line:b.lines)
                if (line.startsWith("store ") || line.contains("call ") || line.contains("alloca ") ||
                        line.contains("undef") || line.contains("poison") || line.startsWith("invoke ")) return false;
            Set<String> varying=definitions(surrounding), local=definitions(inner);
            Map<String,String> seed=new LinkedHashMap<>(), updates=new LinkedHashMap<>(), defs=new LinkedHashMap<>();
            Map<String,Integer> refs=new LinkedHashMap<>();
            Set<String> read=new LinkedHashSet<>();
            for (BasicBlock b:inner) for (String line:b.lines) {
                int at=line.indexOf(" = ");
                String rhs=at<0?line:line.substring(at+3);
                if (rhs.startsWith("phi ")) {
                    if (b!=head || !rhs.startsWith("phi i32 ")) return false;
                    String key=line.substring(0,at),a=edgeValue(line,before.name),z=edgeValue(line,body.name);
                    if (a==null || z==null || local.contains(a) || !local.contains(z)) return false;
                    seed.put(key,a);updates.put(key,z);
                    refs.merge(z,1,Integer::sum);
                    continue;
                }
                if (at>=0) defs.put(line.substring(0,at),rhs);
                Matcher load=READ32.matcher(line);
                if (load.matches() && b==head) read.add(load.group(2));
                Matcher use=REGISTER.matcher(rhs);
                while (use.find()) {
                    if (varying.contains(use.group())) return false;
                    refs.merge(use.group(),1,Integer::sum);
                }
            }
            if (seed.isEmpty() || seed.size()>3 || new HashSet<>(updates.values()).size()!=updates.size()) return false;
            String cursor=null;
            int n=0;
            BasicBlock entry=graph.get("entry");
            for (String address:read) {
                Matcher gep=ARRAY_GEP.matcher(defs.getOrDefault(address,""));
                if (!gep.matches() || !seed.containsKey(gep.group(3)) ||
                        !entry.lines.contains(gep.group(2)+" = alloca "+gep.group(1))) continue;
                Integer size=constant(gep.group(1).substring(1,gep.group(1).indexOf(' ')));
                if (size==null || size<=0 || size>room/seed.size()) continue;
                cursor=gep.group(3); n=size; break;
            }
            if (cursor==null || seed.get(cursor).equals("undef")) return false;
            List<String> sums=new ArrayList<>(seed.keySet());
            sums.remove(cursor);
            for (String q:sums) {
                String next=updates.get(q);
                if (refs.getOrDefault(q,0)!=1 || refs.getOrDefault(next,0)!=1) return false;
                Matcher step=BINARY.matcher(defs.getOrDefault(next,""));
                if (!step.matches() || !(step.group(1).equals("add") && (step.group(2).equals(q) || step.group(3).equals(q))
                        || step.group(1).equals("sub") && step.group(2).equals(q))) return false;
            }

            Map<String,String> renamed=new LinkedHashMap<>();
            List<String> replay=new ArrayList<>();
            String payload=null;
            boolean scan=false;
            if (seed.size()==1 && head.lines.size()==(head==test?5:4)) {
                String line=head.lines.get(1);
                int at=line.indexOf(" = ");
                if (at<1 || !line.contains(" = getelementptr ")) return false;
                String addr=line.substring(0,at);
                Matcher load=READ32.matcher(head.lines.get(2));
                if (!load.matches() || !load.group(2).equals(addr) || n>32768) return false;
                String value=load.group(1),readLine=head.lines.get(2);
                String compare=test.lines.get(test.lines.size()-2);
                String prefix=branch.group(1)+" = ";
                if (!compare.startsWith(prefix)) return false;
                Matcher cmp=COMPARE.matcher(compare.substring(prefix.length()));
                if (!cmp.matches() || !value.equals(cmp.group(2)) && !value.equals(cmp.group(3))) return false;
                String bound=cmp.group(value.equals(cmp.group(2))?3:2);
                if (local.contains(bound)) return false;
                if (cmp.group(1).equals("ne")) readLine=value+" = add i32 "+bound+", 0";
                replay.add(line);
                boolean visible=false;
                for (BasicBlock b:graph.values()) if (!inner.contains(b)) for (String text:b.lines) {
                    Matcher tokens=REGISTER.matcher(text);
                    while (tokens.find()) if (value.equals(tokens.group())) visible=true;
                }
                if (visible && !cmp.group(1).equals("ne") && n<=room/2) payload=value;
                else replay.add(readLine);
                renamed.put(addr,"");
                renamed.put(value,"");
                scan=true;
            }
            for (BasicBlock b:graph.values()) if (!inner.contains(b)) for (String line:b.lines) {
                Matcher use=REGISTER.matcher(line);
                while (use.find()) if (local.contains(use.group()) && !seed.containsKey(use.group())
                        && !renamed.containsKey(use.group())) return false;
            }
            List<String> trail=scan && n>=1?path(body,cursor,updates.get(cursor)):List.of();
            if (head!=test) absorb(graph,head,test,test.lines);
            int columns=payload==null?seed.size():2;
            int stride=room/columns>=((n+3)&-4)?4:1;
            int capacity=((n+stride-1)/stride)*stride;
            room-=capacity*columns;
            String table=optimizedName(),type="["+capacity+" x ["+columns+" x i32]]";
            entry.lines.add(0,table+" = alloca "+type+", align 16");
            BasicBlock clear=new BasicBlock("p6clear"+nextOptimized++);
            BasicBlock hit=new BasicBlock("p6reuse"+nextOptimized++);
            BasicBlock save=new BasicBlock("p6keep"+nextOptimized++);
            String inc=optimizedName();
            String i=appendInstruction(clear.lines,"phi i32 [ 0, %"+init.name+" ], [ "+inc+", %"+clear.name+" ]");
            String cell=ptr(clear.lines,table,type,i,0);
            if (stride==1) clear.lines.add("store i32 0, ptr "+cell);
            else clear.lines.add("store <"+(columns*stride)+" x i32> zeroinitializer, ptr "+cell+", align 16");
            clear.lines.add(inc+" = add i32 "+i+", "+stride);
            String again=appendInstruction(clear.lines,"icmp slt i32 "+inc+", "+n);
            clear.lines.add("br i1 "+again+", label %"+clear.name+", label %"+top.name);
            init.lines.set(init.lines.size()-1,"br label %"+clear.name);
            top.lines.replaceAll(x->x.contains(" = phi ")?x.replace(", %"+init.name+" ]",", %"+clear.name+" ]"):x);

            renamed.replaceAll((k,v)->optimizedName());
            seed.keySet().forEach(q->renamed.put(q,optimizedName()));
            for (BasicBlock b:inner) b.lines.replaceAll(line->renameValues(line,renamed));
            head.lines.set(head.lines.size()-1,"br i1 "+branch.group(1)+", label %"+body.name+", label %"+save.name);

            String start=seed.get(cursor);
            before.lines.remove(before.lines.size()-1);
            String tag=ptr(before.lines,table,type,start,0);
            String encoded=appendInstruction(before.lines,"load i32, ptr "+tag);

            String cached=appendInstruction(before.lines,"icmp ne i32 "+encoded+", 0");

            BasicBlock cold=head;
            if (scan) {
                cold=new BasicBlock("p6cold"+nextOptimized++);
                cold.lines.add("br label %"+head.name);
                graph.put(cold.name,cold);
                head.lines.set(0,head.lines.get(0).replace(", %"+before.name+" ]",", %"+cold.name+" ]"));
            }
            before.lines.add("br i1 "+cached+", label %"+hit.name+", label %"+cold.name);
            String value=appendInstruction(hit.lines,"sub i32 "+encoded+", 1");
            String stored=appendInstruction(save.lines,"add i32 "+renamed.get(cursor)+", 1");
            Map<String,String> values=new LinkedHashMap<>();
            values.put(cursor,value);
            int col=0;
            for (String sum:sums) {
                col++;
                String readCell=ptr(hit.lines,table,type,start,col);
                String delta=appendInstruction(hit.lines,"load i32, ptr "+readCell);
                values.put(sum,appendInstruction(hit.lines,"add i32 "+seed.get(sum)+", "+delta));
                String writeCell=ptr(save.lines,table,type,start,col);
                String diff=appendInstruction(save.lines,"sub i32 "+renamed.get(sum)+", "+seed.get(sum));
                save.lines.add("store i32 "+diff+", ptr "+writeCell);
            }
            if (payload!=null) {
                String from=ptr(hit.lines,table,type,start,1);
                values.put(payload,appendInstruction(hit.lines,"load i32, ptr "+from));
            }
            BasicBlock finish=save;
            String row=start;
            if (!trail.isEmpty()) {

                BasicBlock fill=new BasicBlock("p6suffix"+nextOptimized++);
                finish=new BasicBlock("p6saved"+nextOptimized++);
                graph.put(fill.name,fill);
                graph.put(finish.name,finish);
                save.lines.add("br label %"+fill.name);
                row=optimizedName();
                Map<String,String> changed=new LinkedHashMap<>();
                changed.put(cursor,row);
                for (String line:trail) {
                    int at=line.indexOf(" = ");
                    changed.put(line.substring(0,at),appendInstruction(fill.lines,renameValues(line.substring(at+3),changed)));
                }
                String at=ptr(fill.lines,table,type,row,0);
                String more=appendInstruction(fill.lines,"icmp ne i32 "+row+", "+renamed.get(cursor));
                fill.lines.add("store i32 "+stored+", ptr "+at);
                if (payload!=null) {
                    String to=ptr(fill.lines,table,type,row,1);
                    fill.lines.add("store i32 "+renamed.get(payload)+", ptr "+to);
                }
                fill.lines.add(0,row+" = phi i32 [ "+start+", %"+save.name+" ], [ "+changed.get(updates.get(cursor))+", %"+fill.name+" ]");
                fill.lines.add("br i1 "+more+", label %"+fill.name+", label %"+finish.name);
            } else {
                save.lines.add("store i32 "+stored+", ptr "+tag);
                if (payload!=null) {
                    String to=ptr(save.lines,table,type,start,1);
                    save.lines.add("store i32 "+renamed.get(payload)+", ptr "+to);
                }
            }
            for (BasicBlock b:List.of(hit,finish)) b.lines.add("br label %"+after.name);
            List<String> merged=new ArrayList<>();
            for (String key:values.keySet()) merged.add(key+" = phi i32 [ "+values.get(key)+", %"+hit.name+
                    " ], [ "+renamed.get(key)+", %"+finish.name+" ]");
            merged.addAll(replay);
            merged.addAll(after.lines);
            after.lines=merged;
            for (BasicBlock b:List.of(clear,hit,save)) graph.put(b.name,b);
            return true;
        }
    }

    private void rotateLoops(Map<String,BasicBlock> blocks) {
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
                    && speculatable(body)) {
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
            for (String name:types.keySet()) live.put(name,optimizedName());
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
            for (String t:temps) init.put(t,optimizedName());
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

    private void addUses(String text, Set<String> live, Deque<String> work) {
        Matcher matcher = REGISTER.matcher(text);
        while (matcher.find()) if (live.add(matcher.group())) work.push(matcher.group());
    }

    private void eliminateDead(java.util.Collection<BasicBlock> blocks) {
        Map<String, String> definitions = new LinkedHashMap<>();
        Set<String> live = new HashSet<>();
        Deque<String> work = new ArrayDeque<>();
        for (BasicBlock block : blocks) for (String line : block.lines) {
            int equals = line.indexOf(" = ");
            if (equals < 0) addUses(line, live, work);
            else {
                String name = line.substring(0, equals);
                String rhs = line.substring(equals + 3);
                definitions.put(name, rhs);
                if (rhs.startsWith("call ")) {
                    if (live.add(name)) work.push(name);
                }
            }
        }
        while (!work.isEmpty()) {
            String definition = definitions.get(work.pop());
            if (definition != null) addUses(definition, live, work);
        }
        for (BasicBlock block : blocks) block.lines.removeIf(line -> {
            int equals = line.indexOf(" = ");
            return equals >= 0 && !live.contains(line.substring(0, equals));
        });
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
            Matcher m=IRGenerator.BINARY.matcher(line.substring(eq+3));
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
            Integer k=IRGenerator.constant(expr[2]);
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

final class BoundaryPeel {
    private final IRGenerator ir;
    BoundaryPeel(IRGenerator ir) { this.ir=ir; }

    private static boolean test(String op,long x,long y) {
        return switch(op) {
            case "eq" -> x==y;
            case "ne" -> x!=y;
            case "sgt" -> x>y;
            case "sge" -> x>=y;
            case "slt" -> x<y;
            default -> x<=y;
        };
    }

    private static Matcher check(BasicBlock b,String name) {
        if (b.lines.size()<2) return null;
        String line=b.lines.get(b.lines.size()-2);
        if (!line.startsWith(name+" = icmp ")) return null;
        Matcher m=COMPARE.matcher(line.substring(name.length()+3));
        return m.matches()?m:null;
    }

    private Map<String,String> emit(List<String> out,Map<String,String> inputs,
                                     BasicBlock body,BasicBlock arm,BasicBlock tail,
                                     Map<String,String> next,boolean clone) {
        Map<String,String> names=new LinkedHashMap<>(inputs);
        for (BasicBlock b:List.of(body,arm,tail)) {
            for (String line:b.lines.subList(0,b.lines.size()-1)) {
                int at=line.indexOf(" = ");
                if (line.contains(" = phi ")) {
                    names.put(line.substring(0,at),renameValues(edgeValue(line,arm.name),names));
                } else if (clone && at>=0) {
                    String rhs=renameValues(line.substring(at+3),names);
                    names.put(line.substring(0,at),ir.appendInstruction(out,rhs));
                } else out.add(renameValues(line,names));
            }
        }
        Map<String,String> state=new LinkedHashMap<>();
        next.forEach((k,v)->state.put(k,renameValues(v,names)));
        return state;
    }

    boolean run(Map<String,BasicBlock> blocks,BasicBlock head) {
        if (head.predecessors.size()!=2 || head.lines.size()<3 || head.lines.size()>9) return false;
        Matcher br=COND.matcher(terminator(head));
        if (!br.matches()) return false;
        Matcher trip=check(head,br.group(1));
        if (trip==null) return false;
        BasicBlock body=blocks.get(br.group(2));
        Matcher cond=COND.matcher(terminator(body));
        if (body==head || body.predecessors.size()!=1 || !cond.matches()) return false;
        Matcher split=check(body,cond.group(1));
        if (split==null || !trip.group(2).equals(split.group(2))) return false;
        BasicBlock yes=blocks.get(cond.group(2)),no=blocks.get(cond.group(3));
        String jump=terminator(yes);
        if (yes==no || yes.predecessors.size()!=1 || no.predecessors.size()!=1
                || !jump.startsWith("br label %") || !jump.equals(terminator(no))) return false;
        BasicBlock tail=blocks.get(jump.substring(10));
        if (tail.predecessors.size()!=2 || !terminator(tail).equals("br label %"+head.name)
                || !head.predecessors.contains(tail)) return false;
        BasicBlock before=head.predecessors.get(head.predecessors.get(0)==tail?1:0);
        if (!terminator(before).equals("br label %"+head.name)
                || new HashSet<>(List.of(head,body,yes,no,tail,before,blocks.get(br.group(3)))).size()!=7)
            return false;
        String index=trip.group(2),limit=trip.group(3),op=trip.group(1);
        Map<String,String> initial=new LinkedHashMap<>(),next=new LinkedHashMap<>();
        for (String line:head.lines.subList(0,head.lines.size()-2)) {
            int at=line.indexOf(" = phi i32 ");
            String start=edgeValue(line,before.name),back=edgeValue(line,tail.name);
            if (at<0 || start==null || back==null || line.contains("undef")) return false;
            initial.put(line.substring(0,at),start);
            next.put(line.substring(0,at),back);
        }
        if (!initial.containsKey(index) || initial.containsKey(limit) || limit.equals("undef")) return false;
        Integer start=constant(initial.get(index)),end=constant(limit),pivot=constant(split.group(3));
        if (start==null || pivot==null) return false;
        int step=0,size=0;
        for (BasicBlock b:List.of(body,yes,no,tail)) {
            size+=b.lines.size();
            for (String s:b.lines) {
                if (s.contains(" = phi ") && (b!=tail || !s.contains(" = phi i32 ")
                        || edgeValue(s,yes.name)==null || edgeValue(s,no.name)==null)) return false;
                if (s.startsWith(next.get(index)+" = ")) {
                    if (b!=tail) return false;
                    Matcher add=BINARY.matcher(s.substring(s.indexOf(" = ")+3));
                    if (!add.matches() || !add.group(2).equals(index)) return false;
                    Integer k=constant(add.group(3));
                    if (k==null) return false;
                    step=add.group(1).equals("add")?k:add.group(1).equals("sub")?-k:0;
                }
            }
        }

        if (step==1) {
            if (!op.equals("slt") && !(op.equals("sle") && end!=null && end<Integer.MAX_VALUE)) return false;
        } else if (step==-1) {
            if (!op.equals("sgt") && !(op.equals("sge") && end!=null && end>Integer.MIN_VALUE)) return false;
        } else return false;
        long distance=((long)pivot-start)*step;
        if (distance<0 || distance>3) return false;
        String pred=split.group(1);
        boolean steady=test(pred,(long)pivot+step,pivot);
        int count=(int)distance+(test(pred,pivot,pivot)==steady?0:1);
        long resume=(long)start+count*step;
        if (count<1 || count>3 || size*count>120 || resume<Integer.MIN_VALUE || resume>Integer.MAX_VALUE
                || end!=null && !test(op,resume,end)) return false;

        BasicBlock join=end==null?new BasicBlock("p6join"+ir.optimizedName().substring(1)):before;
        BasicBlock cursor=before;
        Map<String,String> state=initial;
        Map<String,List<String>> states=new LinkedHashMap<>();
        for (String key:initial.keySet()) states.put(key,new ArrayList<>());
        cursor.lines.remove(cursor.lines.size()-1);
        for (int i=0;i<count;i++) {
            int position=start+i*step;
            if (end==null) {
                for (String key:state.keySet())
                    states.get(key).add("[ "+state.get(key)+", %"+cursor.name+" ]");
                BasicBlock peel=new BasicBlock("p6edge"+ir.optimizedName().substring(1));
                blocks.put(peel.name,peel);
                String active=ir.appendInstruction(cursor.lines,"icmp "+op+" i32 "+position+", "+limit);
                cursor.lines.add("br i1 "+active+", label %"+peel.name+", label %"+join.name);
                cursor=peel;
            }
            Map<String,String> names=new LinkedHashMap<>(state);
            names.put(br.group(1),"true");
            BasicBlock arm=test(pred,position,pivot)?yes:no;
            state=emit(cursor.lines,names,body,arm,tail,next,true);
        }
        if (end==null) {
            cursor.lines.add("br label %"+join.name);
            for (String key:state.keySet()) {
                states.get(key).add("[ "+state.get(key)+", %"+cursor.name+" ]");
                state.put(key,ir.appendInstruction(join.lines,"phi i32 "+String.join(", ",states.get(key))));
            }
            blocks.put(join.name,join);
        }
        join.lines.add("br label %"+head.name);
        List<String> lines=new ArrayList<>();
        Map<String,String> back=emit(lines,Map.of(),body,steady?yes:no,tail,next,false);
        lines.add("br label %"+head.name);
        body.lines=lines;
        int n=0;
        for (String key:initial.keySet())
            head.lines.set(n++,key+" = phi i32 [ "+state.get(key)+", %"+join.name
                    +" ], [ "+back.get(key)+", %"+body.name+" ]");
        for (BasicBlock b:List.of(yes,no,tail)) blocks.remove(b.name);
        return true;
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
            for (String s:t.body) lines.add(IRGenerator.renameValues(s,constants));
            copy=new Copy(symbol,header,lines,t.fresh);
            copies.put(key,copy);
        }
        return line.replace("@"+name+"(",copy.symbol+"(");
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
        Integer n=IRGenerator.constant(source.substring(1,source.indexOf(' ')));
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

    void useHalfwords(String base,String source,IRGenerator.Span values) {
        if (!base.startsWith("@global.") && !base.matches("%v\\d+")) return;
        if (values.lo()>=-32768 && values.hi()<=32767)
            candidates.put(base,new Layout(base,source,"i16",true));
    }

    record Element(String type,boolean signed) {}

    Element scan(String base,IRGenerator.Span threshold,boolean preferHalfwords) {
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

    Element comparison(String base,IRGenerator.Span threshold) {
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

final class ConditionalReads {
    private static final Pattern PHI=Pattern.compile("(%\\w+) = phi i1 .+");
    private static final Pattern SELECT=Pattern.compile("select i1 (true|false|%\\w+), (i32|ptr) (\\S+), \\2 (\\S+)");
    private static final Pattern INDEX=Pattern.compile("(getelementptr \\[\\d+ x i32\\], ptr [^,]+, i32 0, i32 )(%\\w+)");
    private static final Pattern ID=Pattern.compile("%\\w+");
    private final IRGenerator gen;
    ConditionalReads(IRGenerator gen) { this.gen=gen; }

    private record Edge(BasicBlock source,BasicBlock target,String flag) {}
    private boolean collect(BasicBlock join,List<Edge> paths,Set<BasicBlock> remove,Map<String,Integer> uses) {
        if (join.predecessors.size()!=2 || remove.size()>2) return false;
        for (BasicBlock p:join.predecessors) {
            String flag=edgeValue(join.lines.get(0),p.name);
            if (flag==null || remove.contains(p)) return false;
            if (!flag.startsWith("%")) {
                if (!(flag.equals("true") || flag.equals("false"))) return false;
            } else if (p.lines.size()==2 && p.lines.get(0).startsWith(flag+" = phi i1 ")
                    && terminator(p).equals("br label %"+join.name) && uses.getOrDefault(flag,0)==1) {
                remove.add(p);
                if (!collect(p,paths,remove,uses)) return false;
                continue;
            }
            paths.add(new Edge(p,join,flag));
        }
        return true;
    }

    private String type(String rhs) {
        if (rhs.startsWith("getelementptr ")) return "ptr";
        if (rhs.startsWith("load i32, ptr ") || rhs.startsWith("add i32 ") || rhs.startsWith("sub i32 ")) return "i32";
        if (rhs.startsWith("icmp ")) return "i1";
        Matcher pick=SELECT.matcher(rhs);
        return pick.matches()?pick.group(2):null;
    }

    private String cloneRhs(String rhs,List<String> lines,Map<String,String[]> choices) {
        Matcher pick=SELECT.matcher(rhs);
        if (pick.matches() && !pick.group(1).startsWith("%"))
            return pick.group(pick.group(1).equals("true")?3:4);

        Matcher gep=INDEX.matcher(rhs);
        if (gep.matches() && choices.containsKey(gep.group(2))) {
            String[] sel=choices.get(gep.group(2));
            String a=null,b=null;
            for (String line:lines) {
                if (line.endsWith(" = "+gep.group(1)+sel[1])) a=line.substring(0,line.indexOf(' '));
                if (line.endsWith(" = "+gep.group(1)+sel[2])) b=line.substring(0,line.indexOf(' '));
            }
            if (a!=null && b!=null) return "select i1 "+sel[0]+", ptr "+a+", ptr "+b;
        }
        return rhs;
    }

    boolean split(Map<String,BasicBlock> blocks,BasicBlock join) {
        if (join.lines.size()<4 || join.lines.size()>16 || join.predecessors.size()!=2) return false;
        Matcher head=PHI.matcher(join.lines.get(0));
        if (!head.matches()) return false;
        String flag=head.group(1);
        boolean read=false,select=false;
        Map<String,String> types=new LinkedHashMap<>();
        types.put(flag,"i1");
        List<String> body=join.lines.subList(1,join.lines.size()-1);
        for (String line:body) {
            if (line.startsWith("store i32 ")) continue;
            int eq=line.indexOf(" = ");
            if (eq<0) return false;
            String rhs=line.substring(eq+3), kind=type(rhs);
            if (kind==null) return false;
            select|=rhs.startsWith("select i1 "+flag+", ");
            read|=rhs.startsWith("load i32, ptr ");
            types.put(line.substring(0,eq),kind);
        }
        if (!select || !read) return false;
        Map<String,Integer> uses=new HashMap<>();
        for (BasicBlock b:blocks.values()) for (String line:b.lines) {
            int eq=line.indexOf(" = ");
            Matcher refs=ID.matcher(eq<0?line:line.substring(eq+3));
            while (refs.find()) uses.merge(refs.group(),1,Integer::sum);
        }
        List<Edge> paths=new ArrayList<>();
        Set<BasicBlock> remove=new LinkedHashSet<>(), sources=new HashSet<>();
        if (!collect(join,paths,remove,uses)) return false;
        int dynamic=0;
        for (Edge edge:paths) {
            BasicBlock p=edge.source;
            if (!sources.add(p) || p==join || remove.contains(p)) return false;
            if (edge.flag.startsWith("%")) {
                if (!terminator(p).equals("br label %"+edge.target.name)
                        || p.lines.stream().filter(s->s.contains(" = load i32, ptr ")).count()<2) return false;
                dynamic++;
            }
        }
        if (dynamic!=1) return false;

        Matcher branch=COND.matcher(terminator(join));
        String continuation=null;
        if (branch.matches() && !branch.group(2).equals(branch.group(3))) {
            for (int i=2;i<=3;i++) {
                BasicBlock dest=blocks.get(branch.group(i));
                if (dest.lines.size()==1 && terminator(dest).matches("ret i32 -?\\d+")) {
                    continuation=branch.group(5-i);
                    break;
                }
            }
        }

        Map<String,List<String>> incoming=new LinkedHashMap<>();
        for (String n:types.keySet()) incoming.put(n,new ArrayList<>());
        for (Edge edge:paths) {
            BasicBlock p=edge.source;
            if (terminator(p).equals("br label %"+edge.target.name)) p.lines.remove(p.lines.size()-1);
            else {
                BasicBlock trace=new BasicBlock("p6edge"+gen.optimizedName().substring(6));
                blocks.put(trace.name,trace);
                p.lines.set(p.lines.size()-1,renameValues(terminator(p),Map.of("%"+edge.target.name,"%"+trace.name)));
                p=trace;
            }
            Map<String,String> names=new LinkedHashMap<>();
            Map<String,String[]> choices=new HashMap<>();
            names.put(flag,edge.flag);
            for (String line:body) {
                int eq=line.indexOf(" = ");
                if (eq<0) { p.lines.add(renameValues(line,names)); continue; }
                String rhs=cloneRhs(renameValues(line.substring(eq+3),names),p.lines,choices);
                String n=rhs.contains(" ")?gen.appendInstruction(p.lines,rhs):rhs;
                names.put(line.substring(0,eq),n);
                Matcher pick=SELECT.matcher(rhs);
                if (pick.matches() && pick.group(2).equals("i32"))
                    choices.put(n,new String[]{pick.group(1),pick.group(3),pick.group(4)});
            }
            for (String n:types.keySet()) incoming.get(n).add("[ "+names.get(n)+", %"+p.name+" ]");
            if (continuation==null) p.lines.add("br label %"+join.name);
            else {
                names.put("%"+continuation,"%"+join.name);
                p.lines.add(renameValues(terminator(join),names));
            }
        }
        List<String> merged=new ArrayList<>();
        for (var item:types.entrySet()) merged.add(item.getKey()+" = phi "+item.getValue()+" "
                +String.join(", ",incoming.get(item.getKey())));
        merged.add(continuation==null?terminator(join):"br label %"+continuation);
        join.lines=merged;
        for (BasicBlock b:remove) blocks.remove(b.name);
        return true;
    }
}

final class Contraction {
    private final IRGenerator ir;
    private final GuardedScan scans;
    Contraction(IRGenerator ir,GuardedScan scans) { this.ir=ir; this.scans=scans; }

    private record Linear(int a,int b,int c) {
        Linear plus(Linear r) { return new Linear(a+r.a,b+r.b,c+r.c); }
        Linear scale(int k) { return new Linear(a*k,b*k,c*k); }
    }

    private static Linear get(Map<String,Linear> values,String s) {
        Integer k=constant(s);
        return k==null?values.get(s):new Linear(0,0,k);
    }

    private record Step(boolean down,int p,int q,long bias,int divisor) {
        int bound(boolean negate) {
            long b=negate?-bias:bias;
            if (down!=negate ? b < -p || b>=q : b<p || b>=(long)divisor+p) return -1;
            return (int)Math.min(Integer.MAX_VALUE,(Integer.MAX_VALUE-b)/divisor);
        }
    }

    private static Step analyze(Map<String,String> defs,Map<String,Linear> forms,
                                String name,String x,String y,boolean first) {
        Matcher sel=CHOICE.matcher(defs.getOrDefault(name,""));
        if (!sel.matches()) return null;
        Matcher order=COMPARE.matcher(defs.getOrDefault(sel.group(1),""));
        if (!order.matches() || !order.group(1).startsWith("s")) return null;
        boolean reversed=y.equals(order.group(2)) && x.equals(order.group(3));
        if (!reversed && (!x.equals(order.group(2)) || !y.equals(order.group(3)))) return null;
        boolean onTrue=sel.group(3).equals(x);
        if (!onTrue && !sel.group(2).equals(x)) return null;
        boolean down=order.group(1).startsWith("sg")!=reversed;
        if (!onTrue) down=!down;
        Matcher div=BINARY.matcher(defs.getOrDefault(sel.group(onTrue?2:3),""));
        if (!div.matches() || !div.group(1).equals("sdiv")) return null;
        Integer d=constant(div.group(3));
        Linear numerator=forms.get(div.group(2));
        if (d==null || d<2 || numerator==null) return null;
        int p=first?numerator.a:numerator.b, q=first?numerator.b:numerator.a;
        if (p<0 || q<=0 || (long)p+q!=d) return null;
        return new Step(down,p,q,numerator.c,d);
    }

    private String guard(List<String> code,String x,String y,int bound,boolean negate) {
        if (bound<0) return null;
        if (negate) {
            x=ir.appendInstruction(code,"sub i32 0, "+x);
            y=ir.appendInstruction(code,"sub i32 0, "+y);
        }
        String a=ir.appendInstruction(code,"icmp ule i32 "+x+", "+bound);
        String b=ir.appendInstruction(code,"icmp ule i32 "+y+", "+bound);
        return ir.appendInstruction(code,"and i1 "+a+", "+b);
    }

    private record Trips(List<Integer> cuts,int bits,int ratio,int span) {}
    private Trips intervals(Step step,int maximum,boolean flip) {
        if (maximum<0) return null;
        long b=flip?-step.bias:step.bias;
        int p=step.p,d=step.divisor;
        long c=step.down!=flip?b:d-1L-b;
        if (p>0 && d%p==0 && ((d/p)&(d/p-1))==0) {

            int r=d/p, span=r-1-(int)Math.floorDiv(c,p);
            if (span>0 && span<=r && (r-1L)*maximum+span-1<=0xffffffffL)
                return new Trips(List.of(),Integer.numberOfTrailingZeros(r),r,span);
        }
        List<Integer> cuts=new ArrayList<>();
        for (long last=0;last<maximum;) {
            if (cuts.size()==240) return null;
            cuts.add((int)last);
            if (p==0) break;
            long next=(d*(last+1)-1-c)/p;
            if (next<=last) return null;
            last=next;
        }
        return new Trips(cuts,0,0,0);
    }

    private String op(List<String> code,String rhs) {
        return ir.appendInstruction(code,rhs);
    }

    private String count(List<String> out,Trips plan,String gap,Map<Trips,String> known) {
        if (plan==null) return null;
        if (known.containsKey(plan)) return known.get(plan);
        String n;
        if (plan.bits>0) {

            scans.leadingZeros();
            int r=plan.ratio, span=plan.span;
            String key=gap;
            if (span!=r-1) {
                if (r!=2) key=op(out,"mul i32 "+gap+", "+(r-1));
                if (span!=1) key=op(out,"add i32 "+key+", "+(span-1));
                if (span!=r && span!=1) key=op(out,"udiv i32 "+key+", "+span);
            }
            String zeros=op(out,"call i32 @llvm.ctlz.i32(i32 "+key+", i1 false)");
            n=op(out,"sub i32 "+(span==r?31:31+plan.bits)+", "+zeros);
            if (plan.bits!=1) n=op(out,"udiv i32 "+n+", "+plan.bits);
        } else if (plan.cuts.isEmpty()) n="0";
        else if (plan.cuts.size()==1) {
            String live=op(out,"icmp ne i32 "+gap+", 0");
            n=op(out,"zext i1 "+live+" to i32");
        } else {
            String vec="<4 x i32>";
            String v=op(out,"insertelement "+vec+" poison, i32 "+gap+", i32 0");
            String spread=op(out,"shufflevector "+vec+" "+v+", "+vec+" poison, "+vec+" zeroinitializer");
            List<String> partial=new ArrayList<>();
            for (int i=0;i<plan.cuts.size();i+=4) {
                StringJoiner c=new StringJoiner(", ","<",">");
                for (int j=i;j<i+4;j++) c.add("i32 "+(j<plan.cuts.size()?plan.cuts.get(j):Integer.MAX_VALUE));
                String cmp=op(out,"icmp sgt "+vec+" "+spread+", "+c);
                partial.add(op(out,"sext <4 x i1> "+cmp+" to "+vec));
            }
            while (partial.size()>1) {
                List<String> next=new ArrayList<>();
                for (int i=0;i<partial.size();i+=2) next.add(i+1==partial.size()?partial.get(i)
                        :op(out,"add "+vec+" "+partial.get(i)+", "+partial.get(i+1)));
                partial=next;
            }
            String negative=ir.horizontal(out,"add",partial.get(0));
            n=op(out,"sub i32 0, "+negative);
        }
        known.put(plan,n);
        return n;
    }

    private String pick(List<String> out,String flag,String left,String right) {
        if (left==null) return right;
        if (right==null || left.equals(right)) return left;
        return op(out,"select i1 "+flag+", i32 "+left+", i32 "+right);
    }

    private static final int SPLIT=0;
    private record Bin(int prior,List<Integer> limits) {}
    private List<Bin> split(Trips plan) {
        int parts=1<<SPLIT;
        List<Bin> table=new ArrayList<>();
        for (int z=0;z<=32;z++) for (int t=0;t<parts;t++) {
            long base=z==32?0:1L<<(31-z);
            long low=base+(base*t+parts-1)/parts;
            long end=base+(base*(t+1)+parts-1)/parts;
            int prior=0;
            List<Integer> local=new ArrayList<>();
            for (int c:plan.cuts) {
                if (c<low) prior++;
                else if (c+1L<end) local.add(c);
                else break;
            }
            table.add(new Bin(prior,local));
        }
        return table;
    }

    private String lookup(List<String> code,String gap,String pos,String order,
                          Trips xp,Trips xn,Trips yp,Trips yn) {
        Map<Trips,List<Bin>> rows=new LinkedHashMap<>();
        int width=0;
        for (Trips t:new Trips[]{xp,xn,yp,yn}) {
            if (t==null || rows.containsKey(t)) continue;
            if (t.bits!=0 || t.cuts.size()<6) return null;
            List<Bin> bins=split(t);
            rows.put(t,bins);
            for (Bin b:bins) width=Math.max(width,b.limits.size());
        }
        if (width>12 || width==0 || rows.isEmpty() || !scans.allowTables(rows.size())) return null;
        if (width>2) width=(width+3)&-4;
        String span="["+(width+1)+" x i32]";
        String layout="["+(33<<SPLIT)+" x "+span+"]";
        Map<Trips,String> pointers=new HashMap<>();
        for (var item:rows.entrySet()) {
            StringJoiner array=new StringJoiner(", ","[","]");
            for (Bin b:item.getValue()) {
                StringJoiner row=new StringJoiner(", ",span+" [","]");
                row.add("i32 "+b.prior);
                for (int j=0;j<width;j++)
                    row.add("i32 "+(j<b.limits.size()?b.limits.get(j):Integer.MAX_VALUE));
                array.add(row.toString());
            }
            pointers.put(item.getKey(),scans.thresholds(layout+" "+array));
        }
        String x=choosePtr(code,pos,pointers.get(xp),pointers.get(xn));
        String y=choosePtr(code,pos,pointers.get(yp),pointers.get(yn));
        String table=choosePtr(code,order,y,x);
        scans.leadingZeros();
        String z=op(code,"call i32 @llvm.ctlz.i32(i32 "+gap+", i1 false)");
        if (SPLIT!=0) {
            String shift=op(code,"and i32 "+z+", 31");
            String top=op(code,"shl i32 "+gap+", "+shift);
            String piece=op(code,"lshr i32 "+top+", "+(31-SPLIT));
            String small=op(code,"and i32 "+piece+", "+((1<<SPLIT)-1));
            String base=op(code,"shl i32 "+z+", "+SPLIT);
            z=op(code,"or i32 "+base+", "+small);
        }
        String ptr=op(code,"getelementptr "+layout+", ptr "+table+", i32 0, i32 "+z+", i32 0");
        String result=op(code,"load i32, ptr "+ptr);
        if (width<=2) {
            for (int i=1;i<=width;i++) {
                String p=op(code,"getelementptr i32, ptr "+ptr+", i32 "+i);
                String cutoff=op(code,"load i32, ptr "+p);
                String active=op(code,"icmp sgt i32 "+gap+", "+cutoff);
                String one=op(code,"zext i1 "+active+" to i32");
                result=op(code,"add i32 "+result+", "+one);
            }
            return result;
        }
        String vec="<4 x i32>",total=null;
        String v=op(code,"insertelement "+vec+" poison, i32 "+gap+", i32 0");
        String spread=op(code,"shufflevector "+vec+" "+v+", "+vec+" poison, "+vec+" zeroinitializer");
        for (int i=1;i<=width;i+=4) {
            String p=op(code,"getelementptr i32, ptr "+ptr+", i32 "+i);
            String c=op(code,"load "+vec+", ptr "+p+", align 4");
            String cmp=op(code,"icmp sgt "+vec+" "+spread+", "+c);
            String delta=op(code,"sext <4 x i1> "+cmp+" to "+vec);
            total=total==null?delta:op(code,"add "+vec+" "+total+", "+delta);
        }
        String adjustment=ir.horizontal(code,"add",total);
        return op(code,"sub i32 "+result+", "+adjustment);
    }

    private String choosePtr(List<String> code,String flag,String left,String right) {
        if (left==null) return right;
        if (right==null || left.equals(right)) return left;
        return op(code,"select i1 "+flag+", ptr "+left+", ptr "+right);
    }

    boolean run(Map<String,BasicBlock> blocks,BasicBlock head) {
        if (head.predecessors.size()!=2 || head.lines.size()<4 || head.lines.size()>5) return false;
        int states=head.lines.size()-2;
        Matcher branch=COND.matcher(terminator(head));
        if (!branch.matches() || !head.lines.get(states).startsWith(branch.group(1)+" = icmp ne i32 ")) return false;
        BasicBlock body=blocks.get(branch.group(2)), exit=blocks.get(branch.group(3));
        if (body==head || body==exit || exit==head || body.predecessors.size()!=1
                || !head.predecessors.contains(body) || !terminator(body).equals("br label %"+head.name)
                || body.lines.size()>20) return false;
        BasicBlock pre=head.predecessors.get(head.predecessors.get(0)==body?1:0);
        if (pre==head || !terminator(pre).equals("br label %"+head.name)) return false;
        Matcher test=COMPARE.matcher(head.lines.get(states).split(" = ",2)[1]);
        if (!test.matches()) return false;
        String a=test.group(2), b=test.group(3);
        if (a.equals(b)) return false;
        Map<String,String> seed=new LinkedHashMap<>(), next=new LinkedHashMap<>(), defs=new HashMap<>();
        for (String line:head.lines.subList(0,states)) {
            int at=line.indexOf(" = phi i32 ");
            if (at<=0 || line.contains("undef") || line.contains("poison")) return false;
            String key=line.substring(0,at);
            seed.put(key,edgeValue(line,pre.name));
            next.put(key,edgeValue(line,body.name));
        }
        if (!seed.containsKey(a) || !seed.containsKey(b) || seed.containsValue(null) || next.containsValue(null)) return false;
        String observer=null;
        for (String k:seed.keySet()) if (!k.equals(a) && !k.equals(b)) observer=k;
        Integer increment=null;
        Map<String,Linear> forms=new HashMap<>();
        forms.put(a,new Linear(1,0,0));
        forms.put(b,new Linear(0,1,0));
        for (String line:body.lines.subList(0,body.lines.size()-1)) {
            int at=line.indexOf(" = ");
            if (at<0 || line.contains("undef") || line.contains("poison")) return false;
            String key=line.substring(0,at), rhs=line.substring(at+3);
            defs.put(key,rhs);
            if (CHOICE.matcher(rhs).matches() || COMPARE.matcher(rhs).matches()) continue;
            Matcher op=BINARY.matcher(rhs);
            if (!op.matches()) return false;
            Integer k=constant(op.group(3));
            if (observer!=null && key.equals(next.get(observer))) {
                if (k==null || !op.group(2).equals(observer)) return false;
                if (op.group(1).equals("add")) increment=k;
                else if (op.group(1).equals("sub")) increment=-k;
                else return false;
                continue;
            }
            if (op.group(1).equals("sdiv")) {
                if (k==null || k<=1) return false;
                continue;
            }
            Linear x=get(forms,op.group(2)), y=get(forms,op.group(3));
            if (x==null || y==null) return false;
            switch (op.group(1)) {
                case "add" -> forms.put(key,x.plus(y));
                case "sub" -> forms.put(key,x.plus(y.scale(-1)));
                case "shl" -> {
                    if (k==null || k<0 || k>=32) return false;
                    forms.put(key,x.scale(1<<k));
                }
                case "mul" -> {
                    Integer left=constant(op.group(2));
                    if (k!=null) forms.put(key,x.scale(k));
                    else if (left!=null) forms.put(key,y.scale(left));
                    else return false;
                }
                default -> { return false; }
            }
        }
        Step x=analyze(defs,forms,next.get(a),a,b,true);
        Step y=analyze(defs,forms,next.get(b),b,a,false);
        if (x==null || y==null || x.down!=y.down) return false;
        int high=Math.min(x.bound(false),y.bound(false)), low=Math.min(x.bound(true),y.bound(true));
        Trips xp=null,yp=null,xn=null,yn=null;
        if (observer!=null) {
            if (increment==null) return false;
            xp=intervals(x,high,false);
            yp=intervals(y,high,false);
            xn=intervals(x,low,true);
            yn=intervals(y,low,true);
            if (xp==null || yp==null) { high=-1; xp=yp=null; }
            if (xn==null || yn==null) { low=-1; xn=yn=null; }
        }
        if (high<0 && low<0) return false;
        String left=seed.get(a), right=seed.get(b);
        BasicBlock join=new BasicBlock("p6contract"+ir.optimizedName().substring(6));
        List<String> code=pre.lines;
        code.remove(code.size()-1);
        String pos=guard(code,left,right,high,false), neg=guard(code,left,right,low,true);
        String ok=pos==null?neg:neg==null?pos:ir.appendInstruction(code,"or i1 "+pos+", "+neg);
        String order=ir.appendInstruction(code,"icmp "+(x.down?"slt":"sgt")+" i32 "+left+", "+right);
        String result=ir.appendInstruction(code,"select i1 "+order+", i32 "+left+", i32 "+right);
        String total=null;
        if (observer!=null) {

            String diff=op(code,"sub i32 "+left+", "+right);
            String mask=op(code,"ashr i32 "+diff+", 31");
            String gap=op(code,"sub i32 "+op(code,"xor i32 "+diff+", "+mask)+", "+mask);
            String n=lookup(code,gap,pos,order,xp,xn,yp,yn);
            if (n==null) {
                Map<Trips,String> counts=new LinkedHashMap<>();
                String tx=pick(code,pos,count(code,xp,gap,counts),count(code,xn,gap,counts));
                String ty=pick(code,pos,count(code,yp,gap,counts),count(code,yn,gap,counts));
                n=pick(code,order,ty,tx);
            }
            if (increment!=1) n=op(code,"mul i32 "+n+", "+increment);
            total=op(code,"add i32 "+seed.get(observer)+", "+n);
        }
        code.add("br i1 "+ok+", label %"+join.name+", label %"+head.name);

        Map<String,String> locals=new LinkedHashMap<>();
        for (String key:seed.keySet()) locals.put(key,ir.optimizedName());
        locals.put(branch.group(1),ir.optimizedName());
        head.lines.replaceAll(s->renameValues(s,locals));
        body.lines.replaceAll(s->renameValues(s,locals));
        head.lines.set(states+1,"br i1 "+locals.get(branch.group(1))+", label %"+body.name+", label %"+join.name);
        for (String key:seed.keySet()) join.lines.add(key+" = phi i32 [ "+(key.equals(observer)?total:result)+", %"+pre.name+
                " ], [ "+locals.get(key)+", %"+head.name+" ]");
        join.lines.add(branch.group(1)+" = icmp ne i32 "+a+", "+b);
        join.lines.add("br label %"+exit.name);
        for (int i=0;i<exit.lines.size() && exit.lines.get(i).contains(" = phi ");i++)
            exit.lines.set(i,exit.lines.get(i).replace(", %"+head.name+" ]",", %"+join.name+" ]"));
        blocks.put(join.name,join);
        return true;
    }
}

final class CycleBuffer {
    private final IRGenerator ir;
    private final Map<String,Integer> hints=new LinkedHashMap<>();
    private final Map<String,String> defs=new LinkedHashMap<>();
    private static final String ARG="(?:%[\\w.$]+|-?\\d+)";
    private static final Pattern MATH=Pattern.compile("(?:add|sub|mul|and|or|xor) i(32|64|128) "+ARG+", "+ARG);
    private static final Pattern CAST=Pattern.compile("(?:trunc|zext|sext) i(?:32|64|128) "+ARG+" to i(32|64|128)");
    private static final Pattern SHIFT=Pattern.compile("(?:shl|lshr|ashr) i(32|64|128) "+ARG+", (\\d{1,3})");

    CycleBuffer(IRGenerator ir) { this.ir=ir; }
    private void collect(Collection<BasicBlock> blocks) {
        defs.clear();
        for (BasicBlock b:blocks) for (String line:b.lines) {
            int i=line.indexOf(" = ");
            if (i>0) defs.put(line.substring(0,i),line.substring(i+3));
        }
    }
    boolean available() { return !hints.isEmpty(); }
    void estimate(Collection<BasicBlock> blocks) {
        collect(blocks);
        int queries=0;
        for (var e:defs.entrySet()) {
            Matcher mod=BINARY.matcher(e.getValue());
            if (!mod.matches() || !mod.group(1).equals("srem")) continue;
            Integer d=constant(mod.group(3));
            if (d==null || d<3 || d>1048576) continue;
            Matcher sum=BINARY.matcher(defs.getOrDefault(mod.group(2),""));
            if (!sum.matches() || !sum.group(1).equals("add")) continue;
            Integer k=constant(sum.group(3));
            Matcher mul=BINARY.matcher(defs.getOrDefault(sum.group(2),""));
            if (k==null || !mul.matches() || !mul.group(1).equals("mul")
                    || !defs.getOrDefault(mul.group(2),"").startsWith("phi i32 ")) continue;
            Integer a=constant(mul.group(3));
            if (a==null || a<2) continue;
            if (++queries>48) break;
            long slope=1,base=0;
            for (int n=1;n<=2048;n++) {
                slope=slope*a%d;
                base=(base*a+k)%d;
                if (slope==1 && base==0) {
                    if (n>=2) hints.put(e.getKey(),n);
                    break;
                }
            }
        }
    }

    private static int width(String rhs) {
        Matcher m=MATH.matcher(rhs),c=CAST.matcher(rhs),s=SHIFT.matcher(rhs);
        if (m.matches()) return Integer.parseInt(m.group(1));
        if (c.matches()) return Integer.parseInt(c.group(1));
        if (s.matches() && Integer.parseInt(s.group(2))<Integer.parseInt(s.group(1))) return Integer.parseInt(s.group(1));
        return 0;
    }

    private record Slice(BasicBlock block,List<String> code,String arg,String result) {}

    private Slice prefix(Map<String,BasicBlock> blocks,BasicBlock b,String arg,String expected) {
        List<String> code=new ArrayList<>();
        Set<String> owned=new HashSet<>();
        String output=null;
        int width=0;
        for (int i=0;i<b.lines.size()-1;i++) {
            String line=b.lines.get(i);
            int at=line.indexOf(" = ");
            if (at<=0 || code.size()>=19) break;
            String rhs=line.substring(at+3);
            int w=width(rhs);
            if (w==0) break;
            Matcher uses=REGISTER.matcher(rhs);
            boolean ok=true;
            while (uses.find()) if (!uses.group().equals(arg) && !owned.contains(uses.group())) ok=false;
            if (!ok) break;
            code.add(line);
            output=line.substring(0,at);
            owned.add(output);
            width=w;
            if (output.equals(expected)) break;
        }
        if (width!=32 || code.size()<3 || expected!=null && !expected.equals(output)) return null;
        owned.remove(output);
        for (BasicBlock q:blocks.values()) for (String line:q.lines) {
            if (q==b && code.contains(line)) continue;
            Matcher used=REGISTER.matcher(line);
            while (used.find()) if (owned.contains(used.group())) return null;
        }
        return new Slice(b,code,arg,output);
    }

    boolean apply(Map<String,BasicBlock> blocks,Map<String,Set<String>> dom) {
        if (hints.isEmpty()) return false;
        for (BasicBlock b:blocks.values()) for (String line:b.lines)
            if (line.contains("call ") && !line.contains(" @llvm.") &&
                    !line.contains(" @read(") && !line.contains(" @write(")) return false;
        collect(blocks.values());
        for (BasicBlock h:new ArrayList<>(blocks.values())) {
            if (h.predecessors.size()<3 || h.predecessors.size()>5 || h.lines.size()<4 || h.lines.size()>9) continue;
            Matcher br=COND.matcher(terminator(h));
            if (!br.matches() || br.group(2).equals(br.group(3))) continue;
            BasicBlock body=blocks.get(br.group(2));
            if (body==h || body.predecessors.size()!=1 || body.lines.size()<6 ||
                    !h.lines.get(h.lines.size()-2).startsWith(br.group(1)+" = icmp slt i32 ")) continue;
            Matcher bound=COMPARE.matcher(defs.getOrDefault(br.group(1),""));
            if (!bound.matches()) continue;
            String counter=bound.group(2),limit=bound.group(3);
            BasicBlock pre=null;
            List<BasicBlock> returns=new ArrayList<>();
            for (BasicBlock p:h.predecessors) {
                if (dom.get(p.name).contains(body.name)) returns.add(p);
                else pre=p;
            }
            if (pre==null || pre==h || returns.size()<2 || returns.size()+1!=h.predecessors.size() ||
                    !terminator(pre).equals("br label %"+h.name)) continue;
            boolean good=true;
            String inc=null;
            Map<String,String> state=new LinkedHashMap<>();
            for (String line:h.lines.subList(0,h.lines.size()-2)) {
                int i=line.indexOf(" = phi i32 ");
                String start=edgeValue(line,pre.name);
                if (i<1 || start==null || start.equals("undef") || start.equals("poison")) { good=false; break; }
                String key=line.substring(0,i);
                state.put(key,line);
                if (key.equals(counter)) inc=start;
            }
            if (!good || !"0".equals(inc) || state.containsKey(limit) ||
                    limit.equals("undef") || limit.equals("poison")) continue;
            for (BasicBlock last:returns) {
                String step=edgeValue(state.get(counter),last.name);
                if (!("add i32 "+counter+", 1").equals(defs.get(step))) good=false;
            }
            if (!good) continue;
            for (var e:state.entrySet()) {
                if (e.getKey().equals(counter)) continue;
                String v=edgeValue(e.getValue(),returns.get(0).name);
                if (!hints.containsKey(v) || returns.stream().anyMatch(q->!v.equals(edgeValue(e.getValue(),q.name)))) continue;
                Slice f=prefix(blocks,body,e.getKey(),v);
                if (f==null) continue;
                int period=hints.get(v);
                Integer trips=constant(limit);
                if (trips!=null && trips<period*8) continue;

                Slice extra=null;
                for (BasicBlock q:returns) {
                    if (q==body || q.predecessors.size()!=1 || q.predecessors.get(0)!=body) continue;
                    extra=prefix(blocks,q,v,null);
                    if (extra!=null) break;
                }
                if (extra==null) continue;
                String initial=edgeValue(e.getValue(),pre.name);
                emit(blocks,pre,h,body,returns,f,extra,period,initial,limit);
                return true;
            }
        }
        return false;
    }

    private String op(BasicBlock b,String rhs) { return ir.appendInstruction(b.lines,rhs); }
    private BasicBlock block(String label) { return new BasicBlock(label+ir.optimizedName().substring(6)); }
    private String clone(BasicBlock b,Slice f,String x) {
        Map<String,String> m=new LinkedHashMap<>();
        m.put(f.arg,x);
        for (String line:f.code) {
            int at=line.indexOf(" = ");
            String name=op(b,renameValues(line.substring(at+3),m));
            m.put(line.substring(0,at),name);
        }
        return m.get(f.result);
    }
    private void emit(Map<String,BasicBlock> blocks,BasicBlock pre,BasicBlock header,BasicBlock body,
                      List<BasicBlock> returns,Slice f,Slice extra,int period,String initial,String limit) {
        BasicBlock fill=block("p6period"),setup=block("p6ready"),choose=block("p6choose");
        BasicBlock read=block("p6cached"),cold=block("p6direct");
        String slot=ir.optimizedName(),base="["+period+" x i64]";
        blocks.get("entry").lines.add(0,slot+" = alloca "+base);
        String prefix="getelementptr "+base+", ptr "+slot+", i32 0, i32 ";
        pre.lines.remove(pre.lines.size()-1);
        String first=clone(pre,f,initial);
        String large=op(pre,"icmp sge i32 "+limit+", "+(period*8));
        pre.lines.add("br i1 "+large+", label %"+fill.name+", label %"+setup.name);

        String inc=ir.optimizedName(),next=ir.optimizedName();
        String j=op(fill,"phi i32 [ 0, %"+pre.name+" ], [ "+inc+", %"+fill.name+" ]");
        String item=op(fill,"phi i32 [ "+first+", %"+pre.name+" ], [ "+next+", %"+fill.name+" ]");
        String annotation=clone(fill,extra,item);
        String high=op(fill,"shl i64 "+op(fill,"zext i32 "+annotation+" to i64")+", 32");
        String record=op(fill,"or i64 "+high+", "+op(fill,"zext i32 "+item+" to i64"));
        String ptr=op(fill,prefix+j);
        fill.lines.add("store i64 "+record+", ptr "+ptr);
        String value=clone(fill,f,item);
        fill.lines.add(next+" = add i32 "+value+", 0");
        fill.lines.add(inc+" = add i32 "+j+", 1");
        String more=op(fill,"icmp ult i32 "+inc+", "+period);
        String exact=op(fill,"freeze i1 "+op(fill,"icmp eq i32 "+value+", "+first));
        fill.lines.add("br i1 "+more+", label %"+fill.name+", label %"+setup.name);
        String use=op(setup,"phi i1 [ false, %"+pre.name+" ], [ "+exact+", %"+fill.name+" ]");
        setup.lines.add("br label %"+header.name);
        for (int i=0;i<header.lines.size()-2;i++)
            header.lines.set(i,header.lines.get(i).replace(", %"+pre.name+" ]",", %"+setup.name+" ]"));

        String following=ir.optimizedName();
        StringJoiner links=new StringJoiner(", ");
        links.add("[ 0, %"+setup.name+" ]");
        for (BasicBlock b:returns) links.add("[ "+following+", %"+b.name+" ]");
        String pos=ir.optimizedName();
        header.lines.add(0,pos+" = phi i32 "+links);
        header.lines.set(header.lines.size()-1,terminator(header).replace("label %"+body.name+",","label %"+choose.name+","));
        choose.lines.add("br i1 "+use+", label %"+read.name+", label %"+cold.name);
        String address=op(read,prefix+pos),word=op(read,"load i64, ptr "+address);
        String x=op(read,"trunc i64 "+word+" to i32");
        String y=op(read,"trunc i64 "+op(read,"lshr i64 "+word+", 32")+" to i32");
        read.lines.add("br label %"+body.name);
        String ordinary=clone(cold,f,f.arg),other=clone(cold,extra,ordinary);
        cold.lines.add("br label %"+body.name);
        body.lines.removeAll(f.code);
        extra.block.lines.removeAll(extra.code);
        BasicBlock prologue=new BasicBlock("");
        prologue.lines.add(f.result+" = phi i32 [ "+x+", %"+read.name+" ], [ "+ordinary+", %"+cold.name+" ]");
        prologue.lines.add(extra.result+" = phi i32 [ "+y+", %"+read.name+" ], [ "+other+", %"+cold.name+" ]");
        String n=op(prologue,"add i32 "+pos+", 1");
        String edge=op(prologue,"icmp eq i32 "+n+", "+period);
        prologue.lines.add(following+" = select i1 "+edge+", i32 0, i32 "+n);
        body.lines.addAll(0,prologue.lines);

        Map<String,BasicBlock> order=new LinkedHashMap<>();
        for (BasicBlock b:blocks.values()) {
            if (b==body) {
                order.put(choose.name,choose);
                order.put(read.name,read);
            }
            order.put(b.name,b);
        }
        for (BasicBlock b:List.of(fill,setup,cold)) order.put(b.name,b);
        blocks.clear();
        blocks.putAll(order);
    }
}

final class CycleReduction {
    private final IRGenerator ir;
    private static final Pattern VARIABLE=Pattern.compile("%[A-Za-z_.$][A-Za-z0-9_.$]*");
    private int period=1, upper=Integer.MAX_VALUE;
    private String variable;

    private record Progression(long first,long step,String addend) {}
    private final Set<Progression> guards=new LinkedHashSet<>();
    private static final Pattern PICK=Pattern.compile("select i1 (%\\w+), i32 (\\S+), i32 (\\S+)");

    CycleReduction(IRGenerator ir) { this.ir=ir; }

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
                        || rhs.startsWith("and i1 ") || rhs.startsWith("or i1 ") || ir.scalarCalls.readOnly(rhs))) return false;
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
        BasicBlock cycle=new BasicBlock("p6cycle"+ir.optimizedName().substring(6));
        BasicBlock done=new BasicBlock("p6scale"+ir.optimizedName().substring(6));
        List<String> pre=l.before().lines;
        String branch=pre.remove(pre.size()-1);
        String fallback=tail.name;
        if (vector!=null || map!=null) {

            BasicBlock dispatch=new BasicBlock("p6dispatch"+ir.optimizedName().substring(6));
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
        String ok=ir.appendInstruction(pre,"icmp sge i32 "+l.limit()+", "+threshold);
        if (upper<Integer.MAX_VALUE) {
            String safe=ir.appendInstruction(pre,"icmp sle i32 "+l.limit()+", "+upper);
            ok=ir.appendInstruction(pre,"and i1 "+ok+", "+safe);
        }
        for (Progression p:guards) {
            String x=ir.appendInstruction(pre,"sext i32 "+p.addend+" to i64");
            String a=ir.appendInstruction(pre,"add i64 "+x+", "+p.first);
            String n=ir.appendInstruction(pre,"sext i32 "+l.limit()+" to i64");
            String span=ir.appendInstruction(pre,"sub i64 "+n+", "+(first+1L));
            String shift=ir.appendInstruction(pre,"mul i64 "+span+", "+p.step);
            String b=ir.appendInstruction(pre,"add i64 "+a+", "+shift);
            String signed=ir.appendInstruction(pre,"icmp "+(p.step>0?"sge":"sle")+" i64 "+a+", 0");
            String fits=ir.appendInstruction(pre,"icmp "+(p.step>0?"sle i64 "+b+", 2147483647":"sge i64 "+b+", -2147483648"));
            ok=ir.appendInstruction(pre,"and i1 "+ok+", "+signed);
            ok=ir.appendInstruction(pre,"and i1 "+ok+", "+fits);
        }
        String width=Integer.toString(period), boundary=Integer.toString(first+period);
        if (variable!=null) {
            String divisor=ir.appendInstruction(pre,"zext i32 "+variable+" to i64");
            String extent=ir.appendInstruction(pre,"mul i64 "+divisor+", "+period);
            String length=ir.appendInstruction(pre,"sub i32 "+l.limit()+", "+first);
            String cap=ir.appendInstruction(pre,"lshr i32 "+length+", "+(map==null?5:6));
            String maximum=ir.appendInstruction(pre,"zext i32 "+cap+" to i64");
            String positive=ir.appendInstruction(pre,"icmp sgt i32 "+variable+", 1");
            String small=ir.appendInstruction(pre,"icmp ule i64 "+extent+", "+maximum);
            ok=ir.appendInstruction(pre,"and i1 "+ok+", "+positive);
            ok=ir.appendInstruction(pre,"and i1 "+ok+", "+small);
            width=ir.appendInstruction(pre,"trunc i64 "+extent+" to i32");
            boundary=ir.appendInstruction(pre,"add i32 "+width+", "+first);
        }
        SignedCycle signed=map==null?null:SignedCycle.match(ir,l,map.state);
        if (map!=null && signed==null) ok=map.guard(l.before(),l.initial().get(map.state),ok);
        pre.add("br i1 "+ok+", label %"+cycle.name+", label %"+fallback);
        Map<String,String> names=new LinkedHashMap<>();
        names.put(l.condition(),"true");
        for (String key:l.initial().keySet()) names.put(key,ir.optimizedName());
        for (String line:l.instructions()) {
            names.put(line.substring(0,line.indexOf(" = ")),ir.optimizedName());
            cycle.lines.add(renameValues(line,names));
        }
        String next=names.get(l.next().get(l.index()));
        String more=ir.appendInstruction(cycle.lines,"icmp slt i32 "+next+", "+boundary);
        String coefficient=null;
        BasicBlock output=done;
        if (map==null) cycle.lines.add("br i1 "+more+", label %"+cycle.name+", label %"+done.name);
        else if (signed!=null) {
            BasicBlock verify=new BasicBlock("p6checksign"+ir.optimizedName().substring(6));
            String valid=signed.observe(l.before(),cycle,verify,l.initial(),names);
            cycle.lines.add("br i1 "+more+", label %"+cycle.name+", label %"+verify.name);
            verify.lines.add("br i1 "+valid+", label %"+done.name+", label %"+fallback);
            blocks.put(verify.name,verify);
        } else {
            coefficient=map.probe(blocks,l,cycle,done,fallback,names,more);
            output=new BasicBlock("p6iterate"+ir.optimizedName().substring(6));
            blocks.put(output.name,output);
        }
        String count=ir.appendInstruction(done.lines,"sub i32 "+l.limit()+", "+first);
        String times=ir.appendInstruction(done.lines,"sdiv i32 "+count+", "+width);
        String skipped=null;
        if (signed!=null) {

            times=ir.appendInstruction(done.lines,"sub i32 "+times+", 1");
            String inner=ir.appendInstruction(done.lines,"sub i32 "+times+", 1");
            skipped=ir.appendInstruction(done.lines,"zext i32 "+inner+" to i64");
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
                String scaled=ir.appendInstruction(done.lines,"mul i32 "+times+", "+(index?width:value));
                result=ir.appendInstruction(done.lines,"add i32 "+l.initial().get(key)+", "+scaled);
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

final class CyclicAccess {
    private final IRGenerator ir;
    private static final Pattern INDEX=Pattern.compile("getelementptr \\[\\d+ x i32\\], ptr \\S+, i32 0, i32 (\\S+)");
    private record Phase(String offset,int divisor) {}

    CyclicAccess(IRGenerator ir) { this.ir=ir; }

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
        String ok=ir.appendInstruction(guard,"icmp sge i32 "+l.limit()+", 32");
        for (Phase p:streams) if (!p.offset.equals("0")) {
            Integer k=constant(p.offset);
            if (k!=null && k<0) return false;

            String room=ir.appendInstruction(guard,"sub i32 -2147483648, "+l.limit());
            String fits=ir.appendInstruction(guard,"icmp ule i32 "+p.offset+", "+room);
            ok=ir.appendInstruction(guard,"and i1 "+ok+", "+fits);
        }
        String id=ir.optimizedName().substring(6);
        BasicBlock start=new BasicBlock("p6run"+id), head=new BasicBlock("p6span"+id),
                body=new BasicBlock("p6linear"+id), done=new BasicBlock("p6wrap"+id);
        Map<String,String> names=new LinkedHashMap<>(), init=new LinkedHashMap<>(), next=new LinkedHashMap<>();
        names.put(l.condition(),"true");
        for (String key:l.initial().keySet()) {
            String entry=ir.optimizedName(), inner=ir.optimizedName();
            names.put(key,inner);
            init.put(inner,entry);
            start.lines.add(entry+" = phi i32 [ "+l.initial().get(key)+", %"+l.before().name+" ], [ "+inner+", %"+done.name+" ]");
        }
        String iv=names.get(l.index()), base=init.get(iv);
        String len=ir.appendInstruction(start.lines,"sub i32 "+l.limit()+", "+base);
        Map<Phase,String> displacement=new LinkedHashMap<>();
        for (Phase p:streams) {
            String first=ir.appendInstruction(start.lines,"add i32 "+base+", "+p.offset);
            String phase=ir.appendInstruction(start.lines,"srem i32 "+first+", "+p.divisor);
            String left=ir.appendInstruction(start.lines,"sub i32 "+p.divisor+", "+phase);
            String shorter=ir.appendInstruction(start.lines,"icmp slt i32 "+left+", "+len);
            len=ir.appendInstruction(start.lines,"select i1 "+shorter+", i32 "+left+", i32 "+len);
            displacement.put(p,ir.appendInstruction(start.lines,"sub i32 "+phase+", "+base));
        }
        String stop=ir.appendInstruction(start.lines,"add i32 "+base+", "+len);
        start.lines.add("br label %"+head.name);
        for (String s:l.instructions()) {
            int at=s.indexOf(" = ");
            if (at>=0) {
                String name=s.substring(0,at);
                names.put(name,ir.optimizedName());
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
        String test=ir.appendInstruction(head.lines,"icmp slt i32 "+iv+", "+stop);
        head.lines.add("br i1 "+test+", label %"+body.name+", label %"+done.name);
        String again=ir.appendInstruction(done.lines,"icmp slt i32 "+iv+", "+l.limit());
        done.lines.add("br i1 "+again+", label %"+start.name+", label %"+l.head().name);
        Loop inner=new Loop(start,head,body,init,next,iv,stop);
        if (!ir.vectorize(blocks,inner,false,false)) return false;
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

final class DemandedChoice {
    private final Map<String,Map<String,Boolean>> needed=new HashMap<>();
    private final Set<String> live=new HashSet<>();

    private void require(String value,Map<String,Boolean> facts) {
        if (!value.startsWith("%")) return;
        Map<String,Boolean> old=needed.get(value);
        if (old==null) needed.put(value,facts.isEmpty()?Map.of():new HashMap<>(facts));
        else if (!old.isEmpty()) old.entrySet().retainAll(facts.entrySet());
    }
    private void arm(String value,Map<String,Boolean> facts,String flag,boolean truth) {
        if (facts.size()>=8) { require(value,facts); return; }
        Map<String,Boolean> known=new HashMap<>(facts);
        known.put(flag,truth);
        require(value,known);
    }
    private void operands(String rhs,Map<String,Boolean> facts) {
        Matcher uses=REGISTER.matcher(rhs);
        while (uses.find()) require(uses.group(),facts);
    }
    private boolean transparent(String rhs) {
        return rhs.startsWith("add ") || rhs.startsWith("sub ") || rhs.startsWith("mul ")
                || rhs.startsWith("icmp ") || rhs.startsWith("zext ") || rhs.startsWith("sext ")
                || rhs.startsWith("trunc ") || rhs.startsWith("and ") || rhs.startsWith("or ")
                || rhs.startsWith("xor ") || rhs.startsWith("shl ") || rhs.startsWith("ashr ")
                || rhs.startsWith("lshr ");
    }
    private void reduce(BasicBlock b) {
        Map<String,String> replace=new LinkedHashMap<>();
        needed.clear();
        for (int i=b.lines.size()-1;i>=0;i--) {
            String line=b.lines.get(i);
            int at=line.indexOf(" = ");
            if (at<0) { operands(line,Map.of()); continue; }
            String name=line.substring(0,at), rhs=line.substring(at+3);
            Map<String,Boolean> facts=live.contains(name)?Map.of():needed.getOrDefault(name,Map.of());
            Matcher choice=CHOICE.matcher(rhs);
            if (!choice.matches()) {
                operands(rhs,transparent(rhs)?facts:Map.of());
                continue;
            }
            String flag=choice.group(1),yes=choice.group(2),no=choice.group(3);
            Boolean known=facts.get(flag);
            if (known!=null) {
                String value=known?yes:no;
                if (!value.equals("undef") && !value.equals("poison")) {
                    require(value,facts);
                    replace.put(name,value);
                    continue;
                }
            }
            require(flag,facts);
            arm(yes,facts,flag,true);
            arm(no,facts,flag,false);
        }
        if (replace.isEmpty()) return;
        Map<String,String> resolved=new HashMap<>();
        List<String> out=new ArrayList<>();
        for (String line:b.lines) {
            int at=line.indexOf(" = ");
            String name=at<0?"":line.substring(0,at);
            String v=replace.get(name);
            if (v==null) out.add(renameValues(line,resolved));
            else resolved.put(name,resolved.getOrDefault(v,v));
        }
        b.lines=out;
    }
    void run(Collection<BasicBlock> blocks) {
        List<BasicBlock> candidates=new ArrayList<>();
        Map<String,BasicBlock> local=new HashMap<>();
        for (BasicBlock b:blocks) {
            Set<String> flags=new HashSet<>();
            boolean found=false;
            for (String s:b.lines) {
                int at=s.indexOf(" = select i1 ");
                if (at<0) continue;
                Matcher pick=CHOICE.matcher(s.substring(at+3));
                if (!pick.matches()) continue;
                local.put(s.substring(0,at),b);
                if (!flags.add(pick.group(1))) found=true;
            }
            if (found) candidates.add(b);
        }
        if (candidates.isEmpty()) return;

        for (BasicBlock b:blocks) for (String line:b.lines) {
            int at=line.indexOf(" = ");
            String rhs=at<0?line:line.substring(at+3);
            if (at>=0 && !rhs.startsWith("phi ")) local.put(line.substring(0,at),b);
        }
        for (BasicBlock b:blocks) for (String line:b.lines) {
            boolean phi=line.contains(" = phi ");
            Matcher uses=REGISTER.matcher(line);
            while (uses.find()) if (phi || local.get(uses.group())!=b) live.add(uses.group());
        }
        for (BasicBlock b:candidates) reduce(b);
    }
}

final class DivisorVectors {
    private static final int WIDTH=16;
    private static final String VECTOR="<"+WIDTH+" x i32>";
    private final IRGenerator ir;
    private final StringBuilder globals=new StringBuilder();
    private int count;
    DivisorVectors(IRGenerator generator) { ir=generator; }

    String definitions() { return globals.toString(); }
    private String op(BasicBlock b,String rhs) { return ir.appendInstruction(b.lines,rhs); }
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
        String lane=ir.optimizedName(), div=ir.optimizedName(), next=ir.optimizedName(), nextDiv=ir.optimizedName();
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

final class FeedbackLoop {
    private static final Pattern HEADER=Pattern.compile("(%\\w+) = icmp slt i32 (%\\w+), (\\S+)");
    private static final Pattern REDUCE=Pattern.compile("(%\\w+) = srem i32 (\\S+), (\\d+)");
    private final IRGenerator ir;

    FeedbackLoop(IRGenerator ir) { this.ir=ir; }

    private static BasicBlock single(BasicBlock b) {
        return b.predecessors.size()==1?b.predecessors.get(0):null;
    }
    private static BasicBlock other(BasicBlock b,BasicBlock p) {
        if (b.predecessors.size()!=2 || !b.predecessors.contains(p)) return null;
        return b.predecessors.get(0)==p?b.predecessors.get(1):b.predecessors.get(0);
    }
    private static boolean mentions(String rhs,Set<String> names) {
        Matcher m=REGISTER.matcher(rhs);
        while (m.find()) if (names.contains(m.group())) return true;
        return false;
    }
    private static boolean pure(String rhs) {
        return rhs.startsWith("phi i32 ") || BINARY.matcher(rhs).matches() ||
                rhs.startsWith("icmp ") || rhs.startsWith("select ") ||
                rhs.startsWith("load i32, ptr ") || rhs.startsWith("getelementptr ") ||
                rhs.startsWith("zext ") || rhs.startsWith("and ") || rhs.startsWith("or ");
    }
    private String op(BasicBlock b,String rhs) { return ir.appendInstruction(b.lines,rhs); }
    private BasicBlock fresh(String prefix) {
        return new BasicBlock(prefix+ir.optimizedName().substring(6));
    }

    private static boolean compactScan(BasicBlock inner) {
        if (inner.lines.size()!=5) return false;
        Matcher address=ARRAY_GEP.matcher(inner.lines.get(1));
        if (!address.find()) return false;
        String type=address.group(1);
        Integer words=constant(type.substring(1,type.indexOf(' ')));
        return words!=null && words>0 && words<=4096;
    }

    boolean run(Map<String,BasicBlock> blocks,BasicBlock top) {
        int n=top.lines.size()-2;
        if (n<2 || n>5 || top.predecessors.size()!=2) return false;
        Matcher ctrl=COND.matcher(terminator(top)),cmp=HEADER.matcher(top.lines.get(n));
        if (!ctrl.matches() || !cmp.matches() || !cmp.group(1).equals(ctrl.group(1))) return false;
        String index=cmp.group(2),limit=cmp.group(3);
        Integer count=constant(limit);
        if (limit.equals("undef") || limit.equals("poison") || count!=null && count<8192) return false;
        BasicBlock start=blocks.get(ctrl.group(2));
        if (single(start)!=top || !terminator(start).startsWith("br label %")) return false;
        BasicBlock inner=blocks.get(terminator(start).substring(10)), back=other(inner,start);
        if (back==null || !terminator(back).equals("br label %"+inner.name)) return false;

        List<BasicBlock> region=new ArrayList<>(List.of(start,inner));
        BasicBlock tail=null;
        for (int i=1;i<region.size();i++) {
            BasicBlock b=region.get(i);
            String t=terminator(b);
            Matcher branch=COND.matcher(t);
            List<String> targets;
            if (branch.matches()) targets=List.of(branch.group(2),branch.group(3));
            else if (t.startsWith("br label %")) targets=List.of(t.substring(10));
            else return false;
            for (String name:targets) {
                BasicBlock dst=blocks.get(name);
                if (dst==back) continue;
                if (terminator(dst).equals("br label %"+top.name)) {
                    if (tail!=null && tail!=dst) return false;
                    tail=dst;
                } else {
                    int known=region.indexOf(dst);
                    if (known>=0 && known<=i) return false;
                    if (known<0) {
                        if (region.size()>=5) return false;
                        region.add(dst);
                    }
                }
            }
        }
        if (tail==null) return false;
        for (BasicBlock b:region.subList(2,region.size()))
            if (!region.containsAll(b.predecessors)) return false;
        if (!region.containsAll(back.predecessors) || !region.containsAll(tail.predecessors)) return false;
        BasicBlock before=other(top,tail);
        if (before==null || !terminator(before).equals("br label %"+top.name)) return false;
        region.add(back);
        region.add(tail);
        if (inner.lines.size()<2 || inner.lines.get(1).contains(" = phi ")) return false;
        Set<BasicBlock> members=new HashSet<>(region);
        if (members.size()!=region.size() || !members.add(top) || !members.add(before) ||
                !members.add(blocks.get(ctrl.group(3)))) return false;

        Map<String,String> init=new LinkedHashMap<>(),next=new LinkedHashMap<>();
        for (String line:top.lines.subList(0,n)) {
            if (!line.contains(" = phi i32 ") || line.contains("undef") || line.contains("poison")) return false;
            String state=line.substring(0,line.indexOf(" = "));
            String a=edgeValue(line,before.name),b=edgeValue(line,tail.name);
            if (a==null || b==null) return false;
            init.put(state,a);
            next.put(state,b);
        }
        if (!"0".equals(init.get(index)) || !tail.lines.contains(next.get(index)+" = add i32 "+index+", 1"))
            return false;

        Set<String> local=new HashSet<>(init.keySet()), reads=new HashSet<>(), reduced=new HashSet<>();
        local.add(ctrl.group(1));
        Set<String> outsideTail=new HashSet<>();
        int length=0;
        for (BasicBlock b:region) {
            length+=b.lines.size();
            if (length>64) return false;
            for (String line:b.lines) {
                if (line.contains("poison") || line.contains("undef")) return false;
                int at=line.indexOf(" = ");
                if (at<0 && !line.startsWith("br ")) return false;
                String rhs=at<0?line:line.substring(at+3);
                if (at>=0 && (!pure(rhs) || b!=inner && rhs.startsWith("phi "))) return false;
                Matcher use=REGISTER.matcher(rhs);
                while (use.find()) {
                    String v=use.group();
                    if (v.equals(index) && !line.startsWith(next.get(index)+" = ")) return false;
                    if (v.equals(next.get(index))) return false;
                    if (b!=tail) outsideTail.add(v);
                }
                if (at<0) continue;
                String name=line.substring(0,at);
                local.add(name);
                if (b!=start && (b!=tail || mentions(rhs,reads))) reads.add(name);
                Matcher m=REDUCE.matcher(line);
                if (m.matches() && constant(m.group(3))!=null && constant(m.group(3))<=1048576)
                    reduced.add(name);
            }
        }
        if (local.contains(limit)) return false;
        for (String v:next.values()) if (v.equals(index)) return false;
        for (var e:next.entrySet())
            if (!e.getKey().equals(index) && e.getValue().equals(next.get(index))) return false;

        boolean benefit=false;
        Loop suffix=new Loop(before,top,tail,init,next,index,limit);
        List<String> exact=new ArrayList<>();
        Set<String> sums=new LinkedHashSet<>();
        Map<String,SignedCycle> modular=new LinkedHashMap<>();
        for (String key:init.keySet()) if (!key.equals(index)) {
            if (!outsideTail.contains(key)) {
                SignedCycle observer=SignedCycle.match(ir,suffix,key);
                if (observer!=null) { modular.put(key,observer); continue; }
                if (OrbitReduction.additive(suffix,key)) { sums.add(key); continue; }
            }
            String to=next.get(key);
            if (reduced.contains(to) && reads.contains(to)) benefit=true;
            exact.add(key);
        }
        if (!benefit || exact.isEmpty()) return false;

        if (region.size()==5 && compactScan(inner)) {
            BasicBlock stub=region.get(2);
            Matcher c=COND.matcher(terminator(inner));
            if (single(stub)==inner && stub.lines.size()==1
                    && terminator(stub).startsWith("br label %") && c.matches()) {
                String pass=terminator(stub).substring(10);
                String yes=c.group(2).equals(stub.name)?pass:c.group(2);
                String no=c.group(3).equals(stub.name)?pass:c.group(3);
                if (yes.equals(back.name) && no.equals(tail.name)) {
                    inner.lines.set(4,"br i1 "+c.group(1)+", label %"+yes+", label %"+no);
                    region.remove(stub);
                    blocks.remove(stub.name);
                }
            }
        }
        emit(blocks,region,suffix,exact,sums,modular);
        return true;
    }

    private void emit(Map<String,BasicBlock> blocks,List<BasicBlock> region,
                      Loop loop,List<String> exact,Set<String> sums,Map<String,SignedCycle> modular) {
        BasicBlock before=loop.before(), top=loop.head();
        BasicBlock anchor=fresh("p6checkpoint"),check=fresh("p6check"),skip=fresh("p6jump");
        BasicBlock miss=fresh("p6miss"),merge=fresh("p6resume");
        Map<String,String> saved=new LinkedHashMap<>(),names=new LinkedHashMap<>(),after=new LinkedHashMap<>();
        Map<BasicBlock,BasicBlock> copy=new LinkedHashMap<>();
        for (String key:loop.initial().keySet()) {
            saved.put(key,ir.optimizedName());
            names.put(key,ir.optimizedName());
        }
        names.put(loop.condition(),"true");
        for (BasicBlock b:region) {
            BasicBlock c=fresh("p6try");
            copy.put(b,c);
            names.put("%"+b.name,"%"+c.name);
            for (String line:b.lines) {
                int at=line.indexOf(" = ");
                if (at>0) names.put(line.substring(0,at),ir.optimizedName());
            }
        }
        for (BasicBlock b:region) for (String line:b.lines) copy.get(b).lines.add(renameValues(line,names));
        BasicBlock first=copy.get(region.get(0)),last=copy.get(loop.body());
        last.lines.remove(last.lines.size()-1);
        for (String key:loop.initial().keySet()) {
            String value=renameValues(loop.next().get(key),names);
            after.put(key,value);
            anchor.lines.add(saved.get(key)+" = phi i32 [ "+loop.initial().get(key)+", %"+before.name+" ], [ "+value+", %"+check.name+" ]");
            first.lines.add(0,names.get(key)+" = phi i32 [ "+saved.get(key)+", %"+anchor.name+" ], [ "+value+", %"+last.name+" ]");
        }
        before.lines.remove(before.lines.size()-1);
        String large=op(before,"icmp sge i32 "+loop.limit()+", 8192");
        String cap=op(before,"lshr i32 "+loop.limit()+", 5");
        before.lines.add("br i1 "+large+", label %"+anchor.name+", label %"+miss.name);

        String begin=saved.get(loop.index()),end=after.get(loop.index());
        String twice=op(anchor,"add i32 "+begin+", "+begin);
        String target=op(anchor,"add i32 "+twice+", 128");
        String less=op(anchor,"icmp slt i32 "+target+", "+cap);
        String stop=op(anchor,"select i1 "+less+", i32 "+target+", i32 "+cap);
        anchor.lines.add("br label %"+first.name);
        String same=null;
        for (String key:exact) {
            String eq=op(last,"icmp eq i32 "+after.get(key)+", "+saved.get(key));
            same=same==null?eq:op(last,"and i1 "+same+", "+eq);
        }
        String reached=op(last,"icmp eq i32 "+end+", "+stop);
        String done=op(last,"or i1 "+same+", "+reached);
        BasicBlock trial=fresh("p6test");
        String more=op(check,"icmp slt i32 "+end+", "+cap);
        check.lines.add("br i1 "+more+", label %"+anchor.name+", label %"+miss.name);
        BasicBlock accept=skip;
        if (!modular.isEmpty()) {
            accept=fresh("p6guard");
            String valid=null;
            for (SignedCycle p:modular.values()) {
                String ok=p.observe(anchor,first,last,accept,saved,names);
                valid=valid==null?ok:op(accept,"and i1 "+valid+", "+ok);
            }
            accept.lines.add("br i1 "+valid+", label %"+skip.name+", label %"+miss.name);
            blocks.put(accept.name,accept);
        }
        last.lines.add("br i1 "+done+", label %"+trial.name+", label %"+first.name);
        trial.lines.add("br i1 "+same+", label %"+accept.name+", label %"+check.name);
        String count=op(skip,"sub i32 "+loop.limit()+", "+end);
        String steps=op(skip,"sub i32 "+end+", "+begin);
        String times=op(skip,"sdiv i32 "+count+", "+steps);
        String times64=null;
        if (!modular.isEmpty()) {
            String positive=op(skip,"icmp sgt i32 "+times+", 0");
            String fewer=op(skip,"sub i32 "+times+", 1");
            String replay=op(skip,"select i1 "+positive+", i32 "+fewer+", i32 0");
            String monotone=null;
            for (SignedCycle p:modular.values()) {
                String ok=p.monotone(skip);
                monotone=monotone==null?ok:op(skip,"and i1 "+monotone+", "+ok);
            }
            times=op(skip,"select i1 "+monotone+", i32 "+times+", i32 "+replay);
            times64=op(skip,"zext i32 "+times+" to i64");
        }
        int j=0;
        for (String key:loop.initial().keySet()) {
            String v=after.get(key);
            if (modular.containsKey(key)) v=modular.get(key).skip(skip,v,times64);
            else if (sums.contains(key) || key.equals(loop.index())) {
                String delta=key.equals(loop.index())?steps:op(skip,"sub i32 "+v+", "+saved.get(key));
                String change=op(skip,"mul i32 "+times+", "+delta);
                v=op(skip,"add i32 "+v+", "+change);
            }

            String incoming="phi i32 [ "+loop.initial().get(key)+", %"+before.name+" ], [ "
                    +after.get(key)+", %"+check.name+" ]";
            if (accept!=skip) incoming+=", [ "+after.get(key)+", %"+accept.name+" ]";
            String prefix=op(miss,incoming);
            String initial=op(merge,"phi i32 [ "+prefix+", %"+miss.name+" ], [ "+v+", %"+skip.name+" ]");
            top.lines.set(j++,key+" = phi i32 [ "+initial+", %"+merge.name+" ], [ "+loop.next().get(key)+", %"+loop.body().name+" ]");
        }
        skip.lines.add("br label %"+merge.name);
        miss.lines.add("br label %"+merge.name);
        merge.lines.add("br label %"+top.name);
        for (BasicBlock b:copy.values()) blocks.put(b.name,b);
        for (BasicBlock b:List.of(anchor,trial,check,skip,miss,merge)) blocks.put(b.name,b);
    }
}

final class GuardedEntry {
    private final IRGenerator ir;
    private static final Pattern VALUE=Pattern.compile("%[\\w.$]+");
    GuardedEntry(IRGenerator ir) { this.ir=ir; }

    boolean move(Map<String,BasicBlock> blocks,BasicBlock head,BasicBlock before) {
        int last=head.lines.size()-2;
        if (last<1 || last>9 || before==head || !terminator(before).equals("br label %"+head.name)) return false;
        Matcher br=COND.matcher(terminator(head));
        if (!br.matches() || br.group(2).equals(br.group(3))) return false;
        BasicBlock body=blocks.get(br.group(2));
        if (body==head || body==before || body.predecessors.size()!=1 || body.lines.size()>60
                || !head.predecessors.contains(body) || !terminator(body).equals("br label %"+head.name)
                || body.lines.get(0).contains(" = phi ")) return false;
        String check=head.lines.get(last), condition=br.group(1);
        if (!check.startsWith(condition+" = ")) return false;
        String cmp=check.substring(condition.length()+3);
        if (!COMPARE.matcher(cmp).matches()) return false;
        Map<String,String> initial=new LinkedHashMap<>();
        for (String line:head.lines.subList(0,last)) {
            int at=line.indexOf(" = phi i32 ");
            if (at<0) return false;
            String value=edgeValue(line,before.name);
            if (value==null || value.equals("undef")) return false;
            initial.put(line.substring(0,at),value);
        }

        Set<String> local=new HashSet<>(initial.keySet());
        local.add(condition);
        Map<String,String> fresh=new LinkedHashMap<>();
        List<String> chosen=new ArrayList<>(),setup=new ArrayList<>();
        List<String> writes=new ArrayList<>();
        boolean eligible=true;
        MemoryFlow memory=null;
        for (String s:body.lines) {
            Matcher w=WRITE32.matcher(s);
            if (w.matches()) writes.add(w.group(2));
            else if (s.startsWith("store ") || (s.contains(" = call ") &&
                    !ir.scalarCalls.readOnly(s.substring(s.indexOf(" = ")+3)))) eligible=false;
        }
        boolean expensive=false;
        for (String s:body.lines) {
            int at=s.indexOf(" = ");
            if (at<0 || s.contains("undef") || s.contains("poison")) break;
            String name=s.substring(0,at),rhs=s.substring(at+3);
            boolean call=ir.scalarCalls.accepts(rhs);
            if (!call && eligible && rhs.startsWith("call ")) {
                if (memory==null) memory=new MemoryFlow(blocks.values());
                call=ir.scalarCalls.stable(rhs,memory,writes);
            }
            boolean div=rhs.startsWith("sdiv i32 ") || rhs.startsWith("srem i32 ");
            boolean allowed=call || BINARY.matcher(rhs).matches();
            Matcher uses=VALUE.matcher(rhs);
            while (allowed && uses.find()) if (local.contains(uses.group())) allowed=false;
            if (!allowed) {
                if (rhs.startsWith("call ")) break;
                local.add(name);
                continue;
            }
            fresh.put(name,ir.appendInstruction(setup,renameValues(rhs,fresh)));
            chosen.add(s);
            expensive|=call || div;
        }
        if (!expensive) return false;
        BasicBlock run=new BasicBlock("p6guard"+ir.optimizedName().substring(1));
        BasicBlock join=new BasicBlock("p6enter"+ir.optimizedName().substring(1));
        before.lines.remove(before.lines.size()-1);
        String entered=ir.appendInstruction(before.lines,renameValues(cmp,initial));
        before.lines.add("br i1 "+entered+", label %"+run.name+", label %"+join.name);
        run.lines.addAll(setup);
        run.lines.add("br label %"+join.name);
        for (var e:fresh.entrySet())
            join.lines.add(e.getKey()+" = phi i32 [ "+e.getValue()+", %"+run.name+" ], [ 0, %"+before.name+" ]");
        join.lines.add("br label %"+head.name);
        head.lines.replaceAll(s->s.replace(", %"+before.name+" ]",", %"+join.name+" ]"));
        body.lines.removeAll(chosen);
        blocks.put(run.name,run);
        blocks.put(join.name,join);
        return true;
    }
}

final class GuardedScan {
    private static final Pattern ARRAY=Pattern.compile("(%\\w+) = getelementptr \\[(\\d+) x i32\\], ptr (\\S+), i32 0, i32 (\\S+)");
    private final IRGenerator ir;
    private final Set<String> primitives=new LinkedHashSet<>();
    final SentinelScan sentinel;
    GuardedScan(IRGenerator generator,String[] module) {
        ir=generator;
        sentinel=new SentinelScan(generator,primitives,module);
    }
    String definitions() { return String.join("",primitives); }
    private final Map<String,String> intervals=new LinkedHashMap<>();
    boolean allowTables(int n) { return intervals.size()+n<=24; }
    String thresholds(String contents) {
        return intervals.computeIfAbsent(contents,c->{
            String id="@p6.limits."+intervals.size();
            primitives.add(id+" = private unnamed_addr constant "+c+", align 16\n");
            return id;
        });
    }

    void leadingZeros() {
        primitives.add("declare i32 @llvm.ctlz.i32(i32, i1 immarg)\n");
    }

    private BasicBlock block() { return new BasicBlock("p6scan"+ir.optimizedName().substring(1)); }
    private String op(BasicBlock b,String rhs) { return ir.appendInstruction(b.lines,rhs); }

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
        String next=ir.optimizedName();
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
        String iv=ir.optimizedName(), advance=ir.optimizedName();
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

final class GuardedTrace {
    private final IRGenerator ir;
    private final SentinelScan arrays;
    GuardedTrace(IRGenerator compiler,SentinelScan layout) { ir=compiler;arrays=layout; }

    private static final Pattern PICK=Pattern.compile("select i1 %\\w+, i32 (-?\\d+), i32 (-?\\d+)");
    private record Gate(String flag,boolean taken,String index,String pred,String limit) {}
    private record Plan(List<Gate> tests,List<Integer> steps,BasicBlock body,Map<String,String> updates) {}

    private static Integer stride(String key,String value,Map<String,String> defs,boolean up) {
        if (key.equals(value)) return 0;
        Matcher op=BINARY.matcher(defs.getOrDefault(value,""));
        if (!op.matches() || !op.group(2).equals(key)) return null;
        boolean plus=op.group(1).equals("add");
        if (!plus && !op.group(1).equals("sub")) return null;
        int direction=plus==up?1:-1;
        Integer literal=constant(op.group(3));
        if (literal!=null) {
            long k=(long)direction*literal;
            return k>=0 && k<=256 ? (int)k : null;
        }
        String rhs=defs.getOrDefault(op.group(3),"");
        if (rhs.startsWith("zext i1 ") && rhs.endsWith(" to i32") && direction==1) return 1;
        Matcher pick=PICK.matcher(rhs);
        if (!pick.matches()) return null;
        Integer a=constant(pick.group(1)), b=constant(pick.group(2));
        if (a==null || b==null) return null;
        long x=(long)direction*a, y=(long)direction*b;
        return Math.min(x,y)>=0 && Math.max(x,y)<=256 ? (int)Math.max(x,y) : null;
    }

    private static Plan analyze(BasicBlock head,BasicBlock body,List<Gate> path,Map<String,String> phis) {
        if (path.size()<2 || body.lines.size()<4 || body.lines.size()>25 || !head.predecessors.contains(body)) return null;
        Map<String,String> defs=new LinkedHashMap<>();
        for (String line:body.lines.subList(0,body.lines.size()-1)) {
            if (line.contains(" = phi ") || line.contains(" = call ") || line.contains(" = alloca ") ||
                    line.contains("undef") || line.contains("poison")) return null;
            int eq=line.indexOf(" = ");
            if (eq>=0) defs.put(line.substring(0,eq),line.substring(eq+3));
            else if (!line.startsWith("store ")) return null;
        }
        Map<String,String> updates=new LinkedHashMap<>();
        for (var phi:phis.entrySet()) {
            String value=edgeValue(phi.getValue(),body.name);
            if (value==null || value.equals("undef")) return null;
            updates.put(phi.getKey(),value);
        }
        List<Integer> strides=new ArrayList<>();
        int changing=0;
        for (Gate gate:path) {
            if (defs.containsKey(gate.limit) || gate.limit.equals("undef")) return null;
            Integer step=stride(gate.index,updates.get(gate.index),defs,gate.pred.startsWith("sl"));
            if (step==null) return null;
            if (step>0) changing++;
            strides.add(step);
        }
        return changing<2?null:new Plan(List.copyOf(path),strides,body,updates);
    }

    private static Plan find(Map<String,BasicBlock> blocks,BasicBlock head,BasicBlock at,
                             List<Gate> path,Map<String,String> phis) {
        if (at!=head && at.predecessors.size()!=1) return null;
        if (at!=head && terminator(at).equals("br label %"+head.name)) return analyze(head,at,path,phis);
        if (path.size()>=4 || at.lines.size()!=(at==head?phis.size()+2:2)) return null;
        Matcher branch=COND.matcher(terminator(at));
        if (!branch.matches() || branch.group(2).equals(branch.group(3))) return null;
        String test=at.lines.get(at.lines.size()-2),flag=branch.group(1);
        if (!test.startsWith(flag+" = ")) return null;
        Matcher cmp=COMPARE.matcher(test.substring(flag.length()+3));
        if (!cmp.matches() || !cmp.group(1).startsWith("s")) return null;
        boolean left=phis.containsKey(cmp.group(2));
        if (left==phis.containsKey(cmp.group(3))) return null;
        String index=cmp.group(left?2:3), limit=cmp.group(left?3:2);
        for (Gate g:path) if (g.index.equals(index)) return null;
        Plan best=null;
        for (int j=2;j<=3;j++) {
            BasicBlock next=blocks.get(branch.group(j));
            if (next==head || next==at) continue;
            boolean taken=j==2;
            boolean up=(cmp.group(1).startsWith("sl")==left)==taken;
            boolean inclusive=cmp.group(1).endsWith("e")==taken;
            String pred=(up?"sl":"sg")+(inclusive?"e":"t");
            path.add(new Gate(flag,taken,index,pred,limit));
            Plan plan=find(blocks,head,next,path,phis);
            path.remove(path.size()-1);
            if (plan!=null && (best==null || plan.tests.size()>best.tests.size()
                    || (plan.tests.size()==best.tests.size() && plan.body.lines.size()>best.body.lines.size()))) best=plan;
        }
        return best;
    }

    private String op(BasicBlock b,String rhs) { return ir.appendInstruction(b.lines,rhs); }
    private BasicBlock block() { return new BasicBlock("p6trace"+ir.optimizedName().substring(1)); }

    private static final Pattern STREAM=Pattern.compile("(getelementptr \\[\\d+ x i32\\], ptr (\\S+), i32 0, i32 )(%\\w+)");
    private static final Pattern SWITCH=Pattern.compile("select i1 (%\\w+), i32 (0|1), i32 (0|1)");
    private record Stream(String load,String index,String ptr,int capacity,String op,String predicate,boolean whenTrue) {}

    private List<Stream> streams(Plan plan,Map<String,BasicBlock> blocks) {
        List<Stream> found=new ArrayList<>();
        Map<String,String> defs=new LinkedHashMap<>();
        List<String> stores=new ArrayList<>(), lines=plan.body.lines;
        for (String line:lines.subList(0,lines.size()-1)) {
            int eq=line.indexOf(" = ");
            if (eq>=0) defs.put(line.substring(0,eq),line.substring(eq+3));
            else {
                Matcher store=WRITE32.matcher(line);
                if (!store.matches()) return List.of();
                stores.add(store.group(2));
            }
        }
        MemoryFlow flow=new MemoryFlow(blocks.values());
        for (String line:lines) {
            Matcher read=READ32.matcher(line);
            if (!read.matches()) continue;
            Matcher stream=STREAM.matcher(defs.getOrDefault(read.group(2),""));
            if (!stream.matches()) continue;
            String index=stream.group(3), base=stream.group(2);
            int capacity=arrays.capacity(base);
            if (capacity<16 || stores.stream().anyMatch(p->flow.root(p).equals(base) || !flow.separate(base,p))) continue;
            Matcher step=BINARY.matcher(defs.getOrDefault(plan.updates.get(index),""));
            if (!step.matches() || !step.group(2).equals(index) ||
                    !(step.group(1).equals("add") || step.group(1).equals("sub"))) continue;
            Matcher select=SWITCH.matcher(defs.getOrDefault(step.group(3),""));
            if (!select.matches() || select.group(2).equals(select.group(3))) continue;
            found.add(new Stream(read.group(1),index,stream.group(1),capacity,step.group(1),select.group(1),select.group(2).equals("1")));
        }
        return found;
    }

    private String fits(BasicBlock where,Plan plan,Map<String,String> values,int width,List<Stream> streams) {
        String ok=null;
        for (int i=0;i<plan.tests.size();i++) {
            Gate g=plan.tests.get(i);
            String x=op(where,"freeze i32 "+values.get(g.index));
            String y=op(where,"freeze i32 "+g.limit);
            int delta=plan.steps.get(i)*(width-1);
            String wide=op(where,"sext i32 "+x+" to i64");
            String limit=op(where,"sext i32 "+y+" to i64");
            String side=g.pred.startsWith("sl")?"add":"sub";
            String end=op(where,side+" i64 "+wide+", "+delta);
            String test=op(where,"icmp "+g.pred+" i64 "+end+", "+limit);
            ok=ok==null?test:op(where,"and i1 "+ok+", "+test);
        }
        for (Stream stream:streams) {
            String first=op(where,"freeze i32 "+values.get(stream.index));
            if (stream.op.equals("sub")) first=op(where,"sub i32 "+first+", "+(width-1));
            String fits=op(where,"icmp ule i32 "+first+", "+(stream.capacity-width));
            ok=op(where,"and i1 "+ok+", "+fits);
        }
        return ok;
    }

    boolean run(Map<String,BasicBlock> blocks,BasicBlock head,Set<String> dominating) {
        if (head.predecessors.size()<3 || head.lines.size()<4 || head.lines.size()>7 || dominating==null) return false;
        BasicBlock before=null;
        for (BasicBlock p:head.predecessors)
            if (p!=head && dominating.contains(p.name) && terminator(p).equals("br label %"+head.name)) before=p;
        if (before==null) return false;
        Map<String,String> phis=new LinkedHashMap<>(), seed=new LinkedHashMap<>();
        for (String line:head.lines.subList(0,head.lines.size()-2)) {
            if (!line.contains(" = phi i32 ")) return false;
            String key=line.substring(0,line.indexOf(" = ")), start=edgeValue(line,before.name);
            if (start==null || start.equals("undef")) return false;
            phis.put(key,line);
            seed.put(key,start);
        }
        Plan plan=find(blocks,head,head,new ArrayList<>(),phis);
        if (plan==null || plan.body==before) return false;
        Map<String,Integer> thresholds=new LinkedHashMap<>();
        boolean dynamic=plan.tests.stream().anyMatch(g->constant(g.limit)==null || constant(seed.get(g.index))==null);
        int width=8;
        List<Stream> streams=new ArrayList<>();
        if (dynamic) {
            for (int i=0;i<plan.tests.size();i++) if (plan.steps.get(i)<1) return false;
            streams.addAll(streams(plan,blocks));
        } else {

            long min=Long.MAX_VALUE,max=0;
            for (int i=0;i<plan.tests.size();i++) {
                Gate gate=plan.tests.get(i);
                int stride=plan.steps.get(i);
                Integer first=constant(seed.get(gate.index)), limit=constant(gate.limit);
                if (first==null || limit==null || stride<1) return false;
                int sign=gate.pred.startsWith("sl")?1:-1;
                long end=(long)limit-(gate.pred.endsWith("e")?0:sign);
                if (end+sign*stride>Integer.MAX_VALUE || end+sign*stride<Integer.MIN_VALUE) return false;
                long available=(end-first)*sign+1;
                if (available<2L*width*stride) return false;
                min=Math.min(min,available/stride);
                max=Math.max(max,available/stride);
                thresholds.put(gate.index,(int)(end-(long)sign*(width-1)*stride));
            }
            if (min*8<max) return false;
            for (Stream stream:streams(plan,blocks)) {
                Integer last=thresholds.get(stream.index);
                if (last==null) continue;
                long first=constant(seed.get(stream.index));
                long edge=last+(stream.op.equals("add")?width-1:1-width);
                if (Math.min(first,edge)>=0 && Math.max(first,edge)<stream.capacity) streams.add(stream);
            }
        }
        BasicBlock group=block();
        Map<String,String> state=new LinkedHashMap<>(), namesAtStart=new LinkedHashMap<>();
        for (String key:seed.keySet()) namesAtStart.put(key,ir.optimizedName());
        state.putAll(namesAtStart);
        Map<String,String> forwarded=new LinkedHashMap<>();
        for (int j=0;j<width;j++) {
            Map<String,String> names=new LinkedHashMap<>(state);
            Map<String,String> picks=new HashMap<>();
            Map<String,String> adjacent=new LinkedHashMap<>();
            if (j+1<width) for (Stream stream:streams) {
                String next=op(group,stream.op+" i32 "+state.get(stream.index)+", 1");
                String at=op(group,stream.ptr+next), value=op(group,"load i32, ptr "+at);
                adjacent.put(stream.load,op(group,"freeze i32 "+value));
            }
            for (Gate g:plan.tests) names.put(g.flag,Boolean.toString(g.taken));
            for (String line:plan.body.lines.subList(0,plan.body.lines.size()-1)) {
                int eq=line.indexOf(" = ");
                if (eq>=0) {
                    String key=line.substring(0,eq),rhs=line.substring(eq+3);
                    if (forwarded.containsKey(key)) {names.put(key,forwarded.get(key)); continue;}
                    if (rhs.startsWith("select i1 ")) picks.put(key,rhs);
                    Matcher step=BINARY.matcher(rhs);
                    if (step.matches() && (step.group(1).equals("add") || step.group(1).equals("sub")) &&
                            state.containsKey(step.group(2)) && picks.containsKey(step.group(3))) {
                        String choice=picks.get(step.group(3));
                        Matcher m=PICK.matcher(choice);
                        if (m.matches() && (m.group(1).equals("0") || m.group(2).equals("0"))) {
                            boolean positive=m.group(2).equals("0");
                            String old=state.get(step.group(2));
                            String v=op(group,step.group(1)+" i32 "+old+", "+m.group(positive?1:2));
                            String test=renameValues(choice.substring(0,choice.indexOf(",")),names);
                            names.put(key,op(group,test+", i32 "+(positive?v:old)+", i32 "+(positive?old:v)));
                            continue;
                        }
                    }
                    names.put(key,ir.optimizedName());
                }
                group.lines.add(renameValues(line,names));
            }
            if (j+1<width) for (Stream stream:streams) {
                String v=names.get(stream.load), w=adjacent.get(stream.load);
                String pred=renameValues(stream.predicate,names);
                forwarded.put(stream.load,op(group,"select i1 "+pred+", i32 "+(stream.whenTrue?w:v)+", i32 "+(stream.whenTrue?v:w)));
            }
            for (String key:seed.keySet()) state.put(key,renameValues(plan.updates.get(key),names));
        }
        List<String> header=new ArrayList<>();
        for (String key:seed.keySet())
            header.add(namesAtStart.get(key)+" = phi i32 [ "+seed.get(key)+", %"+before.name+" ], [ "+state.get(key)+", %"+group.name+" ]");
        group.lines.addAll(0,header);
        if (dynamic) {
            before.lines.remove(before.lines.size()-1);
            String enter=fits(before,plan,seed,width,streams);
            String again=fits(group,plan,state,width,streams);
            group.lines.add("br i1 "+again+", label %"+group.name+", label %"+head.name);
            before.lines.add("br i1 "+enter+", label %"+group.name+", label %"+head.name);
            int j=0;
            for (var phi:phis.entrySet()) {
                String key=phi.getKey();
                String extra=", [ "+state.get(key)+", %"+group.name+" ]";
                head.lines.set(j++,phi.getValue()+extra);
            }
        } else {
            String all=null;
            for (Gate gate:plan.tests) {
                String cmp=gate.pred.startsWith("sl")?"sle":"sge";
                String ok=op(group,"icmp "+cmp+" i32 "+state.get(gate.index)+", "+thresholds.get(gate.index));
                all=all==null?ok:op(group,"and i1 "+all+", "+ok);
            }
            group.lines.add("br i1 "+all+", label %"+group.name+", label %"+head.name);
            before.lines.set(before.lines.size()-1,"br label %"+group.name);
            int j=0;
            for (var phi:phis.entrySet()) {
                String key=phi.getKey();
                head.lines.set(j++,phi.getValue().replace("[ "+seed.get(key)+", %"+before.name+" ]",
                        "[ "+state.get(key)+", %"+group.name+" ]"));
            }
        }
        Map<String,BasicBlock> order=new LinkedHashMap<>();
        for (BasicBlock b:blocks.values()) {
            if (b==head) order.put(group.name,group);
            order.put(b.name,b);
        }
        blocks.clear();
        blocks.putAll(order);
        return true;
    }
}

final class IncrementalFold {
    private static final Pattern CELL=Pattern.compile("getelementptr \\[(\\d+) x i32\\], ptr (%\\w+), i32 0, i32 (\\S+)");
    private final IRGenerator ir;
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

    IncrementalFold(IRGenerator ir,Loop loop) { this.ir=ir; this.loop=loop; }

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

    private String op(List<String> code,String text) { return ir.appendInstruction(code,text); }
    private BasicBlock block(String kind) { return new BasicBlock("p6fold"+kind+ir.optimizedName().substring(1)); }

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
        String i=ir.optimizedName(),h=ir.optimizedName();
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
        String value=ir.optimizedName(),tag=ir.optimizedName();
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

final class IndexProjection {
    private final IRGenerator ir;
    private final Map<String,String> local=new HashMap<>();
    private final Map<String,String> ops=new LinkedHashMap<>();
    private final Map<String,String> addresses=new HashMap<>();
    private final String flag,index,dest,selection;
    private final boolean enabled;
    private String input,source;
    private int slot;

    IndexProjection(IRGenerator ir,String flag,String index,String dest,String selection,boolean enabled) {
        this.ir=ir;
        this.flag=flag;
        this.index=index;
        this.dest=dest;
        this.selection=selection;
        this.enabled=enabled;
    }

    private boolean repeated(BasicBlock site) {
        if (site.predecessors.size()!=1) return false;
        BasicBlock h=site.predecessors.get(0);
        if (h==site || h.predecessors.size()!=2 || !terminator(site).equals("br label %"+h.name)) return false;
        Deque<BasicBlock> todo=new ArrayDeque<>();
        Set<BasicBlock> seen=new HashSet<>();
        seen.add(site);
        todo.addAll(h.predecessors);
        while (!todo.isEmpty()) {
            BasicBlock b=todo.pop();
            if (b==h) return true;
            if (seen.add(b)) todo.addAll(b.predecessors);
        }
        return false;
    }

    private boolean trace(String value,int depth) {
        if (value.equals(input) || ops.containsKey(value)) return true;
        if (depth>4) return false;
        String rhs=local.getOrDefault(value,"");
        if (rhs.startsWith("load i32, ptr ")) {
            if (input!=null) return false;
            Matcher a=ARRAY_GEP.matcher(local.getOrDefault(rhs.substring(14),""));
            if (!a.matches()) return false;
            input=value;
            source=a.group(2);
            return true;
        }
        Matcher m=BINARY.matcher(rhs);
        if (!m.matches()) return false;
        Integer k=constant(m.group(3));
        if (k==null || !switch (m.group(1)) {
            case "add","sub","mul" -> true;
            case "srem","sdiv" -> k>1;
            case "shl" -> k>=0 && k<32;
            default -> false;
        }) return false;
        if (!trace(m.group(2),depth+1)) return false;
        ops.put(value,rhs);
        return true;
    }

    boolean eligible(Map<String,BasicBlock> blocks,BasicBlock site,String target) {
        if (!repeated(site)) return false;
        for (String s:site.lines) {
            int at=s.indexOf(" = ");
            if (at>0) local.put(s.substring(0,at),s.substring(at+3));
        }
        Matcher test=COMPARE.matcher(local.getOrDefault(flag,""));
        if (!test.matches()) return false;
        String x=constant(test.group(2))!=null?test.group(3):constant(test.group(3))!=null?test.group(2):null;
        if (x==null || !trace(x,0) || !trace(index,0) || source==null || source.equals(target)) return false;
        String type=local.get(input).substring(14);
        Matcher original=ARRAY_GEP.matcher(local.getOrDefault(type,""));
        if (!original.matches()) return false;
        type=original.group(1);
        Integer n=constant(type.substring(1,type.indexOf(' ')));
        if (n==null || n<32 || !blocks.get("entry").lines.contains(source+" = alloca "+type)) return false;
        ops.put(flag,local.get(flag));
        for (BasicBlock b:blocks.values()) for (String s:b.lines) {
            int at=s.indexOf(" = ");
            if (at<=0) continue;
            Matcher p=ARRAY_GEP.matcher(s.substring(at+3));
            if (p.matches() && p.group(2).equals(source) && p.group(1).equals(type))
                addresses.put(s.substring(0,at),p.group(3));
        }
        int stores=0;
        for (BasicBlock b:blocks.values()) for (String line:b.lines) {
            int at=line.indexOf(" = ");
            String def=at<0?"":line.substring(0,at);
            String rhs=at<0?line:line.substring(at+3);
            Matcher uses=REGISTER.matcher(rhs);
            while (uses.find()) {
                String u=uses.group();
                if (u.equals(source) && !addresses.containsKey(def)) return false;
                if (u.equals(dest) && !def.equals(selection)) return false;
                if ((u.equals(input) || ops.containsKey(u) && !u.equals(flag))
                        && !ops.containsKey(def) && !def.equals(dest)) return false;
                if (addresses.containsKey(u) && !def.equals(input)) {
                    Matcher write=WRITE32.matcher(line);
                    if (!write.matches() || !u.equals(write.group(2)) || line.contains("undef") || line.contains("poison"))
                        return false;
                    stores++;
                }
            }
        }
        return stores>0 && stores<=12;
    }

    String projectedIndex(int first) {
        slot=first;
        return input;
    }

    void apply(Map<String,BasicBlock> blocks) {
        for (BasicBlock b:blocks.values()) {
            List<String> out=new ArrayList<>();
            for (String line:b.lines) {
                if (line.startsWith(flag+" = "))
                    line=flag+" = icmp "+(enabled?"ult":"uge")+" i32 "+input+", "+slot;
                Matcher store=WRITE32.matcher(line);
                if (store.matches() && addresses.containsKey(store.group(2))) {
                    String p=store.group(2);
                    Map<String,String> m=new HashMap<>();
                    m.put(input,store.group(1));
                    for (var e:ops.entrySet())
                        m.put(e.getKey(),ir.appendInstruction(out,renameValues(e.getValue(),m)));
                    String active=m.get(index);
                    String idle=Integer.toString(slot);
                    if (SLOTS>1) {
                        String shard=ir.appendInstruction(out,"and i32 "+addresses.get(p)+", "+(SLOTS-1));
                        idle=ir.appendInstruction(out,"add i32 "+shard+", "+slot);
                    }
                    String encoded=ir.appendInstruction(out,"select i1 "+m.get(flag)+", i32 "
                            +(enabled?active:idle)+", i32 "+(enabled?idle:active));
                    line="store i32 "+encoded+", ptr "+p;
                }
                out.add(line);
            }
            b.lines=out;
        }
    }

    static final int SLOTS=8;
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
        Integer k=IRGenerator.constant(operand);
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
                Matcher op=IRGenerator.BINARY.matcher(line.substring(at+3));
                if (!op.matches()) continue;
                String dest=line.substring(0,at);
                Form left=form(env,op.group(2)),right=form(env,op.group(3)), result=null;
                Integer k=IRGenerator.constant(op.group(3));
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
                        Integer seed=IRGenerator.constant(initial.get(key));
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

final class InterleavedCalls {
    private record Reduction(String credit,int x,String a,String b,String nextA,String nextB,List<String> steps) {}
    private record Call(String dest,String symbol,String u,String v) {}
    private final Map<String,Reduction> available=new HashMap<>();
    private static final Pattern CALL=Pattern.compile("(%[\\w.]+) = call i32 (@[\\w.]+)\\(i32 ([%\\w.-]+), i32 ([%\\w.-]+)\\)");
    private static final Pattern MOVABLE=Pattern.compile("(?:add|sub|mul|xor|and|or|sext|zext|trunc|icmp \\w+|select) i\\d+ .+");
    private static final Pattern SHIFT=Pattern.compile("(?:ashr|lshr|shl) i(32|64|128) [^,]+, (\\d{1,3})");
    private static final Pattern EDGE=Pattern.compile(", %([\\w.$]+) \\]");
    private int serial;

    void note(String symbol,String credit,String argA,String argB,String a,String b,
              String nextA,String nextB,List<String> code) {
        if (symbol==null || !Set.of(argA,argB).equals(Set.of("%arg0","%arg1"))) return;
        int divisions=0;
        for (String line:code) {
            Matcher op=BINARY.matcher(line.substring(line.indexOf(" = ")+3));
            if (!op.matches()) return;
            if (op.group(1).equals("srem") && op.group(3).equals(b)) divisions++;
            else if (!Set.of("add","sub","mul").contains(op.group(1))) return;
        }
        if (divisions==1)
            available.put(symbol,new Reduction(credit,argA.equals("%arg0")?0:1,a,b,nextA,nextB,List.copyOf(code)));
    }

    private Call call(String line) {
        if (!line.contains(" = call i32 @") || line.contains("undef") || line.contains("poison")) return null;
        Matcher m=CALL.matcher(line.strip());
        if (!m.matches() || !available.containsKey(m.group(2))) return null;
        return new Call(m.group(1),m.group(2),m.group(3),m.group(4));
    }

    private boolean movable(String rhs) {
        if (rhs.contains("undef") || rhs.contains("poison")) return false;
        if (MOVABLE.matcher(rhs).matches()) return true;
        Matcher sh=SHIFT.matcher(rhs);
        return sh.matches() && Integer.parseInt(sh.group(2))<Integer.parseInt(sh.group(1));
    }

    private final Map<String,Set<String>> candidates=new HashMap<>();
    private String currentHeader;
    void enter(String header) { currentHeader=header; }

    void cost(Map<String,Span> bounds) {
        if (currentHeader==null || available.isEmpty()) return;
        Set<String> data=new HashSet<>();
        for (var e:bounds.entrySet()) if (e.getValue().hi()<= 511) data.add(e.getKey());
        candidates.put(currentHeader,data);
    }

    private boolean useful(List<Call> calls,Set<String> costs) {
        if (calls.size()<2 || costs==null) return false;
        Set<String> seen=new HashSet<>();
        Reduction r=available.get(calls.get(0).symbol);
        for (Call c:calls) {
            String y=r.x==0?c.v:c.u;
            Integer bound=constant(y);
            if (!seen.add(y) || (bound!=null?bound<=511:costs.contains(y))) return false;
        }
        return true;
    }

    private static String add(List<String> out,String lhs,String rhs) {
        out.add("  "+lhs+" = "+rhs);
        return lhs;
    }

    private String live(List<String> out,String prefix,String gate,List<String> values) {
        for (int i=0;i<values.size();i++) {
            String v=add(out,prefix+"test"+i,"icmp sgt i32 "+values.get(i)+", 127");
            gate=gate==null?v:add(out,prefix+"gate"+i,"and i1 "+gate+", "+v);
        }
        return gate;
    }

    private String emit(List<String> out,String pre,List<Call> calls) {
        Reduction r=available.get(calls.get(0).symbol);
        String id="p6lane."+(serial++)+".", root="%"+id, loop=id+"body", done=id+"tail";
        List<String> args=new ArrayList<>(), guard=new ArrayList<>(), checks=new ArrayList<>(), steps=new ArrayList<>();
        List<String> edges=new ArrayList<>(),resume=new ArrayList<>();
        for (int lane=0;lane<calls.size();lane++) {
            Call c=calls.get(lane);
            String name=root+lane+".";
            Map<String,String> regs=new HashMap<>();
            regs.put(r.a,name+"x");
            regs.put(r.b,name+"y");
            for (String line:r.steps)
                regs.put(line.substring(0,line.indexOf(" = ")),name+"op"+regs.size());
            String x=r.x==0?c.u:c.v, y=r.x==0?c.v:c.u;

            String ex="phi i32 [ "+x+", %"+pre+" ], [ "+regs.get(r.nextA)+", %"+loop+" ]";
            String ey="phi i32 [ "+y+", %"+pre+" ], [ "+regs.get(r.nextB)+", %"+loop+" ]";
            add(edges,regs.get(r.a),ex);
            add(edges,regs.get(r.b),ey);
            for (String line:r.steps) steps.add("  "+renameValues(line,regs));
            guard.add(y);
            checks.add(regs.get(r.nextB));
            String a=add(resume,name+"a",ex), b=add(resume,name+"b",ey);
            args.add("  "+c.dest+" = call i32 "+c.symbol+"(i32 "+(r.x==0?a:b)+", i32 "+(r.x==0?b:a)+")");
        }
        String ready=null;
        String credit=add(out,root+"credit","load i32, ptr "+r.credit);
        ready=add(out,root+"cold","icmp eq i32 "+credit+", 0");
        String start=live(out,root+"start.",ready,guard);
        String suffix=", label %"+loop+", label %"+done;
        out.add("  br i1 "+start+suffix);
        out.add(loop+":");
        out.addAll(edges);
        out.addAll(steps);
        String again=live(out,root+"next.",null,checks);
        out.add("  br i1 "+again+suffix);
        out.add(done+":");
        out.addAll(resume);
        out.addAll(args);
        return done;
    }

    private void function(String[] lines,int first,int end,List<String> out) {
        Map<String,String> exits=new HashMap<>();
        int mark=out.size();
        String original=null,current=null;
        for (int i=first;i<end;i++) {
            String line=lines[i];
            if (line.endsWith(":")) current=original=line.substring(0,line.length()-1).trim();
            Call a=call(line);
            if (a==null || current==null) { out.add(line); continue; }
            List<Call> calls=new ArrayList<>(List.of(a));

            Set<String> later=new HashSet<>(Set.of(a.dest));
            int last=i;
            for (int j=i+1;j<end && j<i+170 && calls.size()<4;j++) {
                String s=lines[j].strip();
                int eq=s.indexOf(" = ");
                if (eq<=0) break;
                String rhs=s.substring(eq+3);
                Matcher input=REGISTER.matcher(rhs);
                boolean dependent=false;
                while (input.find()) if (later.contains(input.group())) dependent=true;
                Call next=call(s);
                if (next!=null && next.symbol.equals(a.symbol) && !dependent) {
                    calls.add(next);
                    later.add(next.dest);
                    last=j;
                } else if (!movable(rhs)) break;
                else if (dependent) later.add(s.substring(0,eq));
            }
            if (last==i || !useful(calls,candidates.get(lines[first]))) { out.add(line); continue; }
            List<String> delayed=new ArrayList<>();
            for (int j=i+1;j<last;j++) {
                String s=lines[j];
                if (call(s)!=null) continue;
                String lhs=s.substring(0,s.indexOf(" = ")).strip();
                (later.contains(lhs)?delayed:out).add(s);
            }
            current=emit(out,current,calls);
            exits.put(original,current);
            out.addAll(delayed);
            i=last;
        }
        if (exits.isEmpty()) return;
        for (int i=mark;i<out.size();i++) {
            String s=out.get(i);
            if (!s.contains(" = phi ") || s.stripLeading().startsWith("%p6lane.")) continue;
            out.set(i,EDGE.matcher(s).replaceAll(m->Matcher.quoteReplacement(", %"+exits.getOrDefault(m.group(1),m.group(1))+" ]")));
        }
    }

    String apply(String module) {
        if (available.isEmpty()) return module;
        String[] lines=module.split("\n",-1);
        List<String> out=new ArrayList<>();
        for (int i=0;i<lines.length;) {
            if (!lines[i].startsWith("define ")) { out.add(lines[i++]); continue; }
            int first=i++;
            while (i<lines.length && !lines[i].equals("}")) i++;
            function(lines,first,i,out);
        }
        return String.join("\n",out);
    }
}

final class LeafCalls {
    private static final Pattern SIG=Pattern.compile("define i32 @(\\w+)\\((i32 %arg\\d+(?:, i32 %arg\\d+){0,3})\\) \\{");
    private static final Pattern CALL=Pattern.compile("(%\\w+) = call i32 @(\\w+)\\((.+)\\)");
    private final IRGenerator ir;
    LeafCalls(IRGenerator ir) { this.ir=ir; }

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
                values.put(line.substring(0,eq),ir.appendInstruction(out,rhs));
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
            key=ir.appendInstruction(result,renameValues(advance,Map.of(coordinate,key)));
            steps.add(key);
            String testHere=ir.appendInstruction(result,renameValues(test,Map.of(coordinate,key)));
            String id=ir.optimizedName().substring(1);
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
            values.put(line.substring(0,at),ir.appendInstruction(out,renameValues(rhs,values)));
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
                String flag=ir.appendInstruction(out,renameValues(test,c));
                if (!leafTrue) flag=ir.appendInstruction(out,"xor i1 "+flag+", true");
                all=all==null?flag:ir.appendInstruction(out,"and i1 "+all+", "+flag);
                if (depth<3) some=some==null?flag:ir.appendInstruction(out,"or i1 "+some+", "+flag);
            }

            if (allowed!=null) all=ir.appendInstruction(out,"and i1 "+allowed+", "+all);
            if (some!=null) {
                String none=ir.appendInstruction(out,"xor i1 "+some+", true");
                allowed=allowed==null?none:ir.appendInstruction(out,"and i1 "+allowed+", "+none);
            }
            String take="p6term"+ir.optimizedName().substring(1),next="p6full"+ir.optimizedName().substring(1);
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
        String check=ir.appendInstruction(result,renameValues(test,Map.of(cmp.group(2),common)));
        String leaves="p6leaf"+ir.optimizedName().substring(1), deeper="p6deep"+ir.optimizedName().substring(1);
        result.add("br i1 "+check+", label %"+(leafTrue?leaves:deeper)+", label %"+(leafTrue?deeper:leaves));
        result.add(leaves+":");
        Map<String,String> local=new HashMap<>();
        for (String text:body.subList(from,body.size())) {
            String line=renameValues(text,local);
            Matcher call=CALL.matcher(line);
            if (!call.matches()) {
                int at=text.indexOf(" = ");
                if (at<0) result.add(line);
                else local.put(text.substring(0,at),ir.appendInstruction(result,line.substring(line.indexOf(" = ")+3)));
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
                    names.put(s.substring(0,at),ir.appendInstruction(result,renameValues(s.substring(at+3),names)));
                }
            }
        }
        result.add(deeper+":");
        result.addAll(lines.subList(split,lines.size()));
        return result;
    }
}

final class LoopStorage {
    private final IRGenerator ir;
    private final MemoryFlow flow;
    private final BasicBlock entry;
    private String scratch;
    LoopStorage(IRGenerator generator,Map<String,BasicBlock> blocks) {
        ir=generator;
        flow=new MemoryFlow(blocks.values());
        entry=blocks.get("entry");
    }
    private record Access(boolean write,String ptr,String value,String text) {}
    private record Plan(Access read,Access write) {}

    private boolean shortLimit(BasicBlock before,Map<String,String> initial,String expression) {
        Matcher cmp=COMPARE.matcher(expression);
        if (!cmp.matches() || !(cmp.group(1).equals("slt") || cmp.group(1).equals("sle"))
                || !"0".equals(initial.get(cmp.group(2)))) return false;
        String prefix=cmp.group(3)+" = ";
        for (String line:before.lines) if (line.startsWith(prefix)) {
            Matcher op=BINARY.matcher(line.substring(prefix.length()));
            if (!op.matches() || !op.group(1).equals("srem")) return false;
            Integer d=constant(op.group(3));
            return d!=null && Math.abs((long)d)<=16;
        }
        return false;
    }
    private String guarded(String ptr,String flag,List<String> pre) {
        if (flag==null) return ptr;
        if (scratch==null) {
            scratch=ir.optimizedName();
            entry.lines.add(0,"store i32 0, ptr "+scratch);
            entry.lines.add(0,scratch+" = alloca i32");
        }
        return ir.appendInstruction(pre,"select i1 "+flag+", ptr "+ptr+", ptr "+scratch);
    }

    boolean promote(Map<String,BasicBlock> blocks,BasicBlock h,String knownFirst) {
        int last=h.lines.size()-2;
        if (last<1 || last>6 || h.predecessors.size()!=2) return false;
        Matcher br=COND.matcher(terminator(h));
        if (!br.matches()) return false;
        BasicBlock body=blocks.get(br.group(2)), exit=blocks.get(br.group(3));
        if (body==exit || body==h || exit==h || body.predecessors.size()!=1 || body.lines.size()>36
                || !terminator(body).equals("br label %"+h.name) || !h.predecessors.contains(body)) return false;
        BasicBlock from=h.predecessors.get(h.predecessors.get(0)==body?1:0);
        if (from==h || from==exit || !terminator(from).equals("br label %"+h.name)) return false;
        if (knownFirst!=null && !knownFirst.equals(body.name)) return false;

        List<Access> memory=new ArrayList<>();
        while (last>0) {
            Matcher r=READ32.matcher(h.lines.get(last));
            if (!r.matches()) break;
            memory.add(new Access(false,r.group(2),r.group(1),h.lines.get(last--)));
        }
        int headerReads=memory.size();
        if (last<1 || headerReads>2) return false;
        String test=h.lines.get(last),prefix=br.group(1)+" = ";
        if (!test.startsWith(prefix) || !COMPARE.matcher(test.substring(prefix.length())).matches()) return false;
        Map<String,String> init=new LinkedHashMap<>();
        for (int i=0;i<last;i++) {
            String line=h.lines.get(i);
            int at=line.indexOf(" = phi i32 ");
            if (at<0) return false;
            String x=edgeValue(line,from.name);
            if (x==null || x.equals("undef")) return false;
            init.put(line.substring(0,at),x);
        }

        Set<String> local=new HashSet<>(init.keySet());
        List<String> readers=new ArrayList<>();
        boolean division=false;
        for (String line:body.lines.subList(0,body.lines.size()-1)) {
            if (line.contains(" = srem ") || line.contains(" = sdiv ")) division=true;
            Matcher r=READ32.matcher(line),w=WRITE32.matcher(line);
            int at=line.indexOf(" = ");
            if (at>=0) local.add(line.substring(0,at));
            if (r.matches()) memory.add(new Access(false,r.group(2),r.group(1),line));
            else if (w.matches()) memory.add(new Access(true,w.group(2),w.group(1),line));
            else if (at<0 || line.contains(" = load ") || line.contains(" = phi ")) return false;
            else if (line.contains(" = call ")) {
                String rhs=line.substring(at+3);
                if (!ir.scalarCalls.readOnly(rhs)) return false;
                if (!ir.scalarCalls.accepts(rhs)) readers.add(rhs);
            }
        }
        List<Plan> plans=new ArrayList<>();
        outer: for (int i=0;i<memory.size();i++) {
            Access r=memory.get(i);
            if (r.write || local.contains(r.ptr) || r.ptr.equals("undef")) continue;
            for (String call:readers)
                if (!ir.scalarCalls.stable(call,flow,List.of(r.ptr))) continue outer;
            Access update=null;
            for (int j=0;j<memory.size();j++) {
                Access other=memory.get(j);
                if (j==i) continue;
                if (r.ptr.equals(other.ptr)) {
                    if (j<i || !other.write || update!=null) continue outer;
                    update=other;
                } else if (other.write && !flow.separate(r.ptr,other.ptr)) continue outer;
            }
            if (update!=null) for (Access other:memory)
                if (other!=r && other!=update && !flow.separate(r.ptr,other.ptr)) continue outer;
            if (update==null && i>=headerReads && division) continue;
            plans.add(new Plan(r,update));
            if (plans.size()==2) break;
        }
        if (plans.isEmpty() || plans.size()<headerReads) return false;
        for (int i=0;i<headerReads;i++) if (plans.get(i).read!=memory.get(i)) return false;
        if (knownFirst==null && shortLimit(from,init,test.substring(prefix.length()))) return false;
        List<String> pre=from.lines;
        String end=pre.remove(pre.size()-1);
        String flag=knownFirst==null && plans.size()>headerReads
                ? ir.appendInstruction(pre,renameValues(test.substring(prefix.length()),init)) : null;
        List<String> commit=new ArrayList<>();
        for (Plan plan:plans) {
            Access r=plan.read,w=plan.write;
            boolean inHeader=h.lines.remove(r.text);
            String ptr=guarded(r.ptr,inHeader?null:flag,pre);
            if (!inHeader) body.lines.remove(r.text);
            if (w==null) pre.add(r.value+" = load i32, ptr "+ptr);
            else {
                String first=ir.appendInstruction(pre,"load i32, ptr "+ptr);
                body.lines.remove(w.text);
                h.lines.add(0,r.value+" = phi i32 [ "+first+", %"+from.name+" ], [ "+w.value+", %"+body.name+" ]");
                commit.add("store i32 "+r.value+", ptr "+ptr);
            }
        }
        pre.add(end);
        if (!commit.isEmpty()) {
            BasicBlock out=new BasicBlock("p6flush"+ir.optimizedName().substring(6));
            out.lines.addAll(commit);
            out.lines.add("br label %"+exit.name);
            h.lines.set(h.lines.size()-1,renameValues(terminator(h),Map.of("%"+exit.name,"%"+out.name)));
            for (int j=0;j<exit.lines.size() && exit.lines.get(j).contains(" = phi ");j++)
                exit.lines.set(j,exit.lines.get(j).replace(", %"+h.name+" ]",", %"+out.name+" ]"));
            blocks.put(out.name,out);
        }
        return true;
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
    private final IRGenerator ir;
    private final Map<String,Shape> globals=new LinkedHashMap<>();
    private final Map<String,String> declaredIn=new LinkedHashMap<>();
    private String current;

    MatrixLayout(IRGenerator ir,String[] lines) {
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
                        String p=ir.appendInstruction(replacement,"getelementptr ["+shape.columns+" x "+columns+"], ptr "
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

final class MemoryFlow {
    private static final Pattern GEP=Pattern.compile("(%\\w+) = getelementptr .+, ptr ([^,]+), .+");
    private static final Pattern OFFSET=Pattern.compile("(%\\w+) = getelementptr i32, ptr ([^,]+), i64 (-?\\d+)");
    private static final Pattern READ=Pattern.compile("(%\\w+) = load i32, ptr (\\S+)");
    private static final Pattern WRITE=Pattern.compile("store i32 ([^,]+), ptr (\\S+)");
    private static final Pattern PICK=Pattern.compile("(%\\w+) = select i1 (%\\w+), ptr ([^,]+), ptr (\\S+)");
    private record Pick(String condition,String left,String right) {}
    private record Location(String base, long index) {}
    private final Map<String,String> parent=new HashMap<>();
    private final Map<String,Location> relative=new HashMap<>();
    private final Set<String> local=new HashSet<>();

    private static final Pattern CELL=Pattern.compile("(%\\w+) = getelementptr \\[(\\d+) x i32\\], ptr (%\\w+), i32 0, i32 (\\S+)");
    private static boolean inside(BasicBlock block,String index,String size) {
        String key=index+" = ";
        for (String line:block.lines) if (line.startsWith(key)) {
            Matcher op=IRGenerator.BINARY.matcher(line.substring(key.length()));
            if (!op.matches()) return false;
            if (op.group(1).equals("srem") && op.group(3).equals(size)) return true;
            Integer n=IRGenerator.constant(op.group(3));
            return n!=null && op.group(2).equals(size) &&
                    ((op.group(1).equals("sub") && n>0) || (op.group(1).equals("add") && n<0));
        }

        if (block.predecessors.size()==1) {
            BasicBlock pred=block.predecessors.get(0);
            Matcher br=IRGenerator.COND.matcher(IRGenerator.terminator(pred));
            if (br.matches() && br.group(2).equals(block.name) && !br.group(3).equals(block.name)) {
                String test=br.group(1)+" = icmp ";
                return pred.lines.contains(test+"slt i32 "+index+", "+size)
                        || pred.lines.contains(test+"sgt i32 "+size+", "+index);
            }
        }
        return false;
    }

    private static boolean prefixOnly(Map<String,BasicBlock> blocks, String base,String cursor,
                                      String dest,String pointer,String select,String store) {
        Map<String,BasicBlock> reads=new LinkedHashMap<>();
        for (BasicBlock block:blocks.values()) for (String line:block.lines) {
            if (!line.contains(base)) continue;
            Matcher cell=CELL.matcher(line);
            if (cell.matches() && cell.group(3).equals(base)) {
                if (cell.group(1).equals(dest)) continue;
                if (!inside(block,cell.group(4),cursor)) return false;
                reads.put(cell.group(1),block);
                continue;
            }
            int a=line.indexOf(" = ");
            Matcher v=IRGenerator.REGISTER.matcher(a<0?line:line.substring(a+3));
            while (v.find()) if (v.group().equals(base)) return false;
        }
        int chosenUses=0;
        for (BasicBlock block:blocks.values()) for (String line:block.lines) {
            int a=line.indexOf(" = ");
            Matcher v=IRGenerator.REGISTER.matcher(a<0?line:line.substring(a+3));
            while (v.find()) {
                String name=v.group();
                if ((name.equals(dest) && !line.equals(select)) ||
                        (name.equals(pointer) && (!line.equals(store) || ++chosenUses!=1))) return false;
                if (reads.containsKey(name)) {
                    Matcher load=READ.matcher(line);
                    if (block!=reads.get(name) || !load.matches() || !load.group(2).equals(name)) return false;
                }
            }
        }
        return chosenUses==1;
    }

    static void appendStore(Map<String,BasicBlock> blocks,IRGenerator.Loop l,Set<String> scratch,int trips) {
        if (l.initial().size()!=2 || trips<=0 || scratch.isEmpty()) return;
        String count=null;
        for (String k:l.initial().keySet()) if (!k.equals(l.index())) count=k;
        if (count==null || !"0".equals(l.initial().get(count))) return;
        List<String> code=l.body().lines;
        for (int i=0;i+1<code.size();i++) {
            Matcher pick=PICK.matcher(code.get(i)),store=WRITE.matcher(code.get(i+1));
            if (!pick.matches() || !store.matches() || !pick.group(1).equals(store.group(2))) continue;
            boolean left=scratch.contains(pick.group(4));
            if (!left && !scratch.contains(pick.group(3))) continue;
            String dest=pick.group(left?3:4),flag=pick.group(2);
            String bump=" = select i1 "+flag+(left?", i32 1, i32 0":", i32 0, i32 1");
            boolean increases=false;
            for (String line:code) if (line.endsWith(bump)) {
                String increment=line.substring(0,line.length()-bump.length());
                String offset=l.next().get(count)+" = add i32 ";
                increases=code.contains(offset+count+", "+increment) || code.contains(offset+increment+", "+count);
                if (increases) break;
            }
            if (!increases) continue;
            for (String line:code) {
                Matcher loc=CELL.matcher(line);
                if (!loc.matches() || !loc.group(1).equals(dest) || !loc.group(4).equals(count)) continue;
                Integer n=IRGenerator.constant(loc.group(2));
                String base=loc.group(3);
                if (n==null || n<trips || !blocks.get("entry").lines.contains(base+" = alloca ["+n+" x i32]")) return;
                if (!prefixOnly(blocks,base,count,dest,pick.group(1),code.get(i),code.get(i+1))) return;

                code.set(i+1,"store i32 "+store.group(1)+", ptr "+dest);
                code.remove(i);
                return;
            }
        }
    }

    MemoryFlow(Collection<BasicBlock> blocks) {
        for (BasicBlock block:blocks) for (String line:block.lines) {
            int alloca=line.indexOf(" = alloca ");
            if (alloca>=0) local.add(line.substring(0,alloca));
            Matcher gep=GEP.matcher(line);
            if (!gep.matches()) continue;
            parent.put(gep.group(1),gep.group(2));
            Matcher m=OFFSET.matcher(line);
            if (m.matches()) {
                long delta=Long.parseLong(m.group(3));
                if (delta>=Integer.MIN_VALUE && delta<=Integer.MAX_VALUE)
                    relative.put(m.group(1),new Location(m.group(2),delta));
            }
        }
    }

    String root(String p) {
        while (parent.containsKey(p)) p=parent.get(p);
        return p;
    }

    boolean separate(String p, String q) {
        if (p.equals(q)) return false;
        Location a=relative.getOrDefault(p,new Location(p,0));
        Location b=relative.getOrDefault(q,new Location(q,0));
        if (a.base.equals(b.base) && a.index!=b.index) return true;
        String x=root(p), y=root(q);

        if (!object(x) || !object(y)) return false;
        return !x.equals(y) && (local.contains(x) || local.contains(y)
                || (x.startsWith("@") && y.startsWith("@")));
    }

    private boolean object(String p) {
        return local.contains(p) || p.startsWith("@") || p.startsWith("%arg");
    }

    private String reachingValue(BasicBlock at,String ptr) {
        String value=null;
        Set<BasicBlock> visited=new HashSet<>();
        Deque<BasicBlock> work=new ArrayDeque<>(at.predecessors);
        int budget=96;
        outer: while (!work.isEmpty()) {
            BasicBlock b=work.pop();
            if (b==at) return null;
            if (!visited.add(b)) continue;
            for (int j=b.lines.size()-1;j>=0;j--) {
                String line=b.lines.get(j);
                if (--budget==0 || line.startsWith(ptr+" = ") || line.contains(" = call ")) return null;
                if (line.startsWith("store ")) {
                    Matcher w=WRITE.matcher(line);
                    if (!w.matches()) return null;
                    if (w.group(2).equals(ptr)) {
                        String stored=w.group(1);
                        if (stored.equals("undef") || (value!=null && !value.equals(stored))) return null;
                        value=stored;
                        continue outer;
                    }
                    if (!separate(w.group(2),ptr)) return null;
                }
                Matcher read=READ.matcher(line);
                if (read.matches() && read.group(2).equals(ptr)) {
                    if (value!=null && !value.equals(read.group(1))) return null;
                    value=read.group(1);
                    continue outer;
                }
            }
            if (b.predecessors.isEmpty()) return null;
            work.addAll(b.predecessors);
        }
        return value;
    }

    void across(Collection<BasicBlock> blocks,Map<String,String> aliases) {
        Map<String,Integer> count=new HashMap<>();
        for (BasicBlock b:blocks) for (String s:b.lines) {
            Matcher read=READ.matcher(s);
            if (read.matches()) count.merge(read.group(2),1,Integer::sum);
            Matcher write=WRITE.matcher(s);
            if (write.matches()) count.merge(write.group(2),1,Integer::sum);
        }
        for (BasicBlock b:blocks) {
            Set<String> defined=new HashSet<>();
            for (String line:b.lines) {
                if (line.startsWith("store ") || line.contains(" = call ")) break;
                int eq=line.indexOf(" = ");
                if (eq>=0) defined.add(line.substring(0,eq));
                Matcher load=READ.matcher(line);
                if (!load.matches() || defined.contains(load.group(2)) || count.get(load.group(2))<2) continue;
                String old=reachingValue(b,load.group(2));
                if (old!=null) aliases.put(load.group(1),old);
            }
        }
    }

    void forward(Collection<BasicBlock> blocks, Map<String,String> aliases) {
        for (BasicBlock b:blocks) {
            Map<String,String> values=new HashMap<>();
            Map<String,Pick> choices=new HashMap<>();
            Map<String,Integer> pending=new HashMap<>();
            List<String> out=new ArrayList<>();
            for (String line:b.lines) {
                Matcher m=READ.matcher(line), w=WRITE.matcher(line);
                Matcher choice=PICK.matcher(line);
                if (choice.matches()) choices.put(choice.group(1),new Pick(choice.group(2),choice.group(3),choice.group(4)));
                if (m.matches()) {
                    String p=m.group(2);
                    String val=values.putIfAbsent(p,m.group(1));
                    if (val!=null && !val.equals("undef")) {
                        aliases.put(m.group(1),val);
                        continue;
                    }

                    Pick pick=choices.get(p);
                    if (pick!=null) {
                        String x=values.get(pick.left), y=values.get(pick.right);
                        if (x!=null && y!=null && !x.equals("undef") && !y.equals("undef")) {
                            out.add(m.group(1)+" = select i1 "+pick.condition+", i32 "+x+", i32 "+y);
                            continue;
                        }
                    }
                    pending.keySet().removeIf(q -> !separate(p,q));
                } else if (w.matches()) {
                    String p=w.group(2);
                    Integer earlier=pending.put(p,out.size());
                    if (earlier!=null) out.set(earlier,null);
                    values.keySet().removeIf(q -> !separate(p,q));
                    values.put(p,w.group(1));
                } else if (line.contains(" = call ") || line.startsWith("store ") || line.contains(" = load ")) {
                    pending.clear();
                    values.clear();
                }
                out.add(line);
            }
            out.removeIf(Objects::isNull);
            b.lines=out;
        }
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
        Integer start = reverse ? Integer.valueOf(0) : IRGenerator.constant(initial.get(index));
        if (start == null || start < 0 || initial.size()<2 || initial.size()>6 || instructions.size()>32) return null;
        Map<String,Op> ops = new LinkedHashMap<>();
        for (String line : instructions) {
            int at = line.indexOf(" = ");
            if (at < 0) return null;
            Matcher m = IRGenerator.BINARY.matcher(line.substring(at+3));
            if (!m.matches()) return null;
            String dst = line.substring(0,at);
            ops.put(dst,new Op(dst,m.group(1),m.group(2),m.group(3)));
        }
        int d = 0;
        for (String name : initial.keySet()) {
            if (name.equals(index)) continue;
            Op out = ops.get(next.get(name));
            if (out == null || !out.code.equals("srem")) return null;
            Integer mod = IRGenerator.constant(out.right);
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
                Integer value = IRGenerator.constant(x);
                if (value != null) {
                    if (value < 0) return null;
                } else {
                    if (!r.guard(x)) return null;
                    r.symbols.add(x);
                }
            }
            Integer right = IRGenerator.constant(op.right);
            switch (op.code) {
                case "add" -> {}
                case "sub" -> {
                    if (!reverse || !op.dst.equals(next.get(index)) || !op.left.equals(index)
                            || !"1".equals(op.right)) return null;
                }
                case "mul" -> { if (right==null && IRGenerator.constant(op.left)==null) return null; }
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
        Integer n = IRGenerator.constant(value);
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
        Integer n=IRGenerator.constant(value);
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
                case "sub" -> a-1;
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
        return a!=null ? a : literal(IRGenerator.constant(x));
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
                    int divisor=IRGenerator.constant(op.right);
                    result=divisor==modulus ? a : literal(((long)start+lane)%divisor);
                } else if (op.code.equals("add") || op.code.equals("sub")) {
                    long[] b=value(forms,op.right);
                    result=literal(0);
                    for (int i=0;i<a.length;i++) result[i]=op.code.equals("add")?(a[i]+b[i])%modulus:
                            (a[i]+modulus-b[i])%modulus;
                } else {
                    Integer scale=IRGenerator.constant(op.right);
                    if (scale==null) {
                        scale=IRGenerator.constant(op.left);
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

final class OrbitReduction {
    private static final Pattern REG=Pattern.compile("%[A-Za-z_.$][A-Za-z0-9_.$]*");
    private static final Pattern SELECT=Pattern.compile("select i1 (%\\w+), i32 (\\S+), i32 (\\S+)");
    private static final Pattern TARGET=Pattern.compile("label %(\\w+)");
    private static final Pattern SLOT=Pattern.compile("%\\w+ = getelementptr \\[(\\d+) x i32\\], ptr \\S+, i32 0, i32 (\\S+)");
    private final IRGenerator ir;

    OrbitReduction(IRGenerator ir) { this.ir=ir; }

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

    private String op(BasicBlock b,String rhs) { return ir.appendInstruction(b.lines,rhs); }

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
        String id=ir.optimizedName().substring(6);
        BasicBlock before=l.before(), dispatch=new BasicBlock("p6default"+id),
                anchor=new BasicBlock("p6anchor"+id), probe=new BasicBlock("p6probe"+id),
                test=new BasicBlock("p6test"+id), found=new BasicBlock("p6repeat"+id);
        Map<String,String> saved=new LinkedHashMap<>(), names=new LinkedHashMap<>(), after=new LinkedHashMap<>();
        for (String key:l.initial().keySet()) {
            saved.put(key,ir.optimizedName());
            names.put(key,ir.optimizedName());
        }
        names.put(l.condition(),"true");
        for (String line:l.instructions()) {
            String dest=line.substring(0,line.indexOf(" = "));
            names.put(dest,ir.optimizedName());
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
            int d=ir.permutationSize(l,state);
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

final class PackedCount {
    private final IRGenerator ir;
    private final Loop l;
    private final boolean inclusive,reverse;
    private static final Pattern ADDRESS=Pattern.compile("(%\\w+) = getelementptr (\\[\\d+ x i32\\]), ptr (\\S+), i32 0, i32 (\\S+)");
    private String base,object,predicate,element,vec,big,sum,threshold;
    private int lanes;
    PackedCount(IRGenerator ir,Loop l,boolean inclusive,boolean reverse) {
        this.ir=ir; this.l=l; this.inclusive=inclusive; this.reverse=reverse;
    }
    private String op(List<String> out,String rhs) { return ir.appendInstruction(out,rhs); }
    private String splat(String type,int size,int value) {
        return "<"+String.join(", ",Collections.nCopies(size,type+" "+value))+">";
    }

    private boolean match(CompactStorage storage) {
        if (l.initial().size()!=2 || l.instructions().size()!=6) return false;
        sum=l.initial().keySet().stream().filter(k->!k.equals(l.index())).findFirst().orElseThrow();
        List<String> lines=new ArrayList<>(l.instructions());
        if (!lines.removeIf(s->s.startsWith(l.next().get(l.index())+" = ")) || lines.size()!=5) return false;
        Matcher addr=ADDRESS.matcher(lines.get(0)),load=READ32.matcher(lines.get(1));
        if (!addr.matches() || !load.matches() || !addr.group(1).equals(load.group(2))
                || !addr.group(4).equals(l.index())) return false;
        object=addr.group(2);
        base=addr.group(3);
        String[] cmp=lines.get(2).split(" = ",2), sel=lines.get(3).split(" = ",2);
        if (cmp.length!=2 || sel.length!=2) return false;
        Matcher test=COMPARE.matcher(cmp[1]);
        if (!test.matches() || !test.group(2).equals(load.group(1))) return false;
        Integer cut=constant(test.group(3));
        if (cut==null) return false;
        CompactStorage.Element layout=storage.comparison(base,new Span(cut,cut));
        if (layout==null) return false;
        String add=l.next().get(sum)+" = add i32 ";
        if (!lines.get(4).equals(add+sum+", "+sel[0]) && !lines.get(4).equals(add+sel[0]+", "+sum)) return false;
        boolean invert=sel[1].equals("select i1 "+cmp[0]+", i32 0, i32 1");
        if (!invert && !sel[1].equals("select i1 "+cmp[0]+", i32 1, i32 0")
                && !sel[1].equals("zext i1 "+cmp[0]+" to i32")) return false;
        predicate=test.group(1);
        if (invert) predicate=switch (predicate) {
            case "eq"->"ne"; case "ne"->"eq"; case "sgt"->"sle"; case "sge"->"slt";
            case "slt"->"sge"; default->"sgt";
        };
        if (!layout.signed() && predicate.startsWith("s")) predicate="u"+predicate.substring(1);
        element=layout.type();
        lanes=element.equals("i8")?16:8;
        vec="<"+lanes+" x "+element+">";
        big="<"+lanes+" x i32>";
        threshold=splat(element,lanes,cut);
        return true;
    }

    private String partial(List<String> out,String ptr) {
        String wide=op(out,"load "+big+", ptr "+ptr+", align 4");
        String values=op(out,"trunc "+big+" "+wide+" to "+vec);
        String flags=op(out,"icmp "+predicate+" "+vec+" "+values+", "+threshold);
        return op(out,"zext <"+lanes+" x i1> "+flags+" to "+vec);
    }
    private String merge(List<String> out,String packed,String old,String wide,int bits) {
        String cast=op(out,"bitcast "+old+" "+packed+" to "+wide);
        String type=bits==8?"i16":"i32";
        int n=64/bits;
        String lo=op(out,"and "+wide+" "+cast+", "+splat(type,n,(1<<bits)-1));
        String hi=op(out,"lshr "+wide+" "+cast+", "+splat(type,n,bits));
        return op(out,"add "+wide+" "+lo+", "+hi);
    }

    boolean emit(Map<String,BasicBlock> blocks,CompactStorage storage) {
        if (!match(storage)) return false;
        int width=lanes*4;
        BasicBlock before=l.before(),head=l.head();
        String suffix=ir.optimizedName().substring(1);
        BasicBlock group=new BasicBlock("p6count"+suffix),exit=new BasicBlock("p6fold"+suffix);
        List<String> setup=new ArrayList<>(),out=group.lines;
        String bound=op(setup,"sext i32 "+l.limit()+" to i64");
        String limit=op(setup,(reverse?"add":"sub")+" i64 "+bound+", "+(width-(inclusive?2:1)));
        String first=op(setup,"sext i32 "+l.start()+" to i64");
        String test=reverse?"icmp sgt i64 ":"icmp slt i64 ";
        String enter=op(setup,test+first+", "+limit);
        if (inclusive) {
            String safe=op(setup,"icmp ne i32 "+l.limit()+", "+(reverse?Integer.MIN_VALUE:Integer.MAX_VALUE));
            enter=op(setup,"and i1 "+enter+", "+safe);
        }
        String iv=ir.optimizedName(),next=ir.optimizedName(),acc=ir.optimizedName(),total=ir.optimizedName();
        String words="<4 x i32>",halves="<8 x i16>";
        out.add(iv+" = phi i32 [ "+l.start()+", %"+before.name+" ], [ "+next+", %"+group.name+" ]");
        out.add(acc+" = phi "+words+" [ zeroinitializer, %"+before.name+" ], [ "+total+", %"+group.name+" ]");
        String index=reverse?op(out,"sub i32 "+iv+", "+(width-1)):iv;
        String p=op(out,"getelementptr "+object+", ptr "+base+", i32 0, i32 "+index);
        List<String> parts=new ArrayList<>();
        for (int j=0;j<width;j+=lanes) {
            String ptr=j==0?p:op(out,"getelementptr i32, ptr "+p+", i64 "+j);
            parts.add(partial(out,ptr));
        }
        String a=op(out,"add "+vec+" "+parts.get(0)+", "+parts.get(1));
        String b=op(out,"add "+vec+" "+parts.get(2)+", "+parts.get(3));
        String n=op(out,"add "+vec+" "+a+", "+b);
        if (lanes==16) n=merge(out,n,vec,halves,8);
        n=merge(out,n,halves,words,16);
        out.add(total+" = add "+words+" "+acc+", "+n);
        out.add(next+" = add i32 "+iv+", "+(reverse?-width:width));
        String wideNext=op(out,"sext i32 "+next+" to i64");
        String again=op(out,test+wideNext+", "+limit);
        out.add("br i1 "+again+", label %"+group.name+", label %"+exit.name);
        String result=l.initial().get(sum);
        for (int j=0;j<4;j++) {
            String word=op(exit.lines,"extractelement "+words+" "+total+", i32 "+j);
            result=op(exit.lines,"add i32 "+result+", "+word);
        }
        exit.lines.add("br label %"+head.name);
        before.lines.remove(before.lines.size()-1);
        before.lines.addAll(setup);
        before.lines.add("br i1 "+enter+", label %"+group.name+", label %"+head.name);
        for (int i=0;i<2;i++) {
            String phi=head.lines.get(i);
            head.lines.set(i,phi+", [ "+(phi.startsWith(sum+" = ")?result:next)+", %"+exit.name+" ]");
        }
        blocks.put(group.name,group);
        blocks.put(exit.name,exit);
        return true;
    }
}

final class PairStream {
    private static final String TYPE="<4 x i32>";
    private static final Pattern ADDRESS=Pattern.compile("getelementptr (\\[\\d+ x i32\\]), ptr (\\S+), i32 0, i32 (\\S+)");
    private static final Pattern USE=Pattern.compile("%[\\w.$]+");
    private final IRGenerator ir;
    private final Loop loop;
    private String base,type;
    private final String[] loaded=new String[2],stored=new String[2];
    private final Set<String> memory=new HashSet<>();

    PairStream(IRGenerator ir,Loop l) { this.ir=ir; loop=l; }

    private boolean analyze() {
        Map<String,Integer> offsets=new HashMap<>(),ptrs=new HashMap<>(),uses=new HashMap<>();
        Set<String> local=new HashSet<>(loop.initial().keySet());
        Map<String,String> defs=new HashMap<>();
        offsets.put(loop.index(),0);
        for (String line:loop.instructions()) {
            if (line.contains("undef") || line.contains("poison")) return false;
            int at=line.indexOf(" = ");
            String name=at<0?null:line.substring(0,at);
            String rhs=at<0?line:line.substring(at+3);
            if (at>=0) {
                local.add(name);
                defs.put(name,rhs);
            }
            Matcher use=USE.matcher(rhs);
            while (use.find()) uses.merge(use.group(),1,Integer::sum);
            Matcher p=ADDRESS.matcher(rhs),r=READ32.matcher(line),w=WRITE32.matcher(line),op=BINARY.matcher(rhs);
            if (p.matches()) {
                if (local.contains(p.group(2)) || !offsets.containsKey(p.group(3))) return false;
                if (base!=null && (!base.equals(p.group(2)) || !type.equals(p.group(1)))) return false;
                base=p.group(2);
                type=p.group(1);
                ptrs.put(name,offsets.get(p.group(3)));
            } else if (r.matches()) {
                Integer side=ptrs.get(r.group(2));
                if (side==null || loaded[side]!=null || stored[0]!=null || stored[1]!=null) return false;
                loaded[side]=name;
            } else if (w.matches()) {
                Integer side=ptrs.get(w.group(2));
                if (side==null || stored[side]!=null) return false;
                stored[side]=w.group(1);
            } else {
                if (op.matches()) {
                    if (op.group(1).equals("srem") || op.group(1).equals("sdiv")) return false;
                    if (op.group(1).equals("add") && loop.index().equals(op.group(2)) && op.group(3).equals("1"))
                        offsets.put(name,1);
                }
                continue;
            }
            memory.add(line);
        }
        if (loaded[0]==null || loaded[1]==null || (stored[0]==null)!=(stored[1]==null)) return false;

        for (String key:loop.initial().keySet()) if (!key.equals(loop.index())) {
            String next=loop.next().get(key);
            if (uses.getOrDefault(key,0)!=1 || uses.containsKey(next)) return false;
            Matcher op=BINARY.matcher(defs.getOrDefault(next,""));
            if (!op.matches()) return false;
            if (op.group(1).equals("add") && (key.equals(op.group(2)) || key.equals(op.group(3)))) continue;
            if (!op.group(1).equals("sub") || !key.equals(op.group(2))) return false;
        }
        return true;
    }

    private String op(List<String> out,String rhs) { return ir.appendInstruction(out,rhs); }

    private String shuffle(List<String> out,String a,String b,int start,int step) {
        return op(out,"shufflevector "+TYPE+" "+a+", "+TYPE+" "+b+", "+TYPE+
                " <i32 "+start+", i32 "+(start+step)+", i32 "+(start+2*step)+", i32 "+(start+3*step)+">");
    }

    private String interleave(List<String> out,String a,String b,int start) {
        return op(out,"shufflevector "+TYPE+" "+a+", "+TYPE+" "+b+", "+TYPE+
                " <i32 "+start+", i32 "+(start+4)+", i32 "+(start+1)+", i32 "+(start+5)+">");
    }

    boolean emit(Map<String,BasicBlock> blocks,boolean inclusive) {
        if (loop.initial().size()>4 || loop.instructions().size()>36 || loop.initial().containsValue("undef")
                || loop.limit().equals("undef") || !analyze()) return false;
        final int width=16, distance=width-(inclusive?2:1), upper=Integer.MAX_VALUE-(inclusive?2:1);
        Integer a=constant(loop.start()),b=constant(loop.limit());
        if (a!=null && a<0 || b!=null && (b>upper || b<distance || a!=null && (long)b-a<distance)) return false;
        IRGenerator.VectorPack p=ir.new VectorPack(loop);
        p.instructions.removeIf(memory::contains);
        Map<String,String> seeds=new LinkedHashMap<>();
        for (String key:loop.initial().keySet()) if (!key.equals(loop.index())) seeds.put(key,ir.optimizedName());
        Map<String,String> accum=new LinkedHashMap<>(seeds);
        String iv=ir.optimizedName();
        String addr=op(p.lines,"getelementptr "+type+", ptr "+base+", i32 0, i32 "+iv);
        String counter=ir.splat(p.lines,iv);
        for (int k=0;k<width;k+=8) {
            String left=k==0?addr:op(p.lines,"getelementptr i32, ptr "+addr+", i64 "+k);
            String right=op(p.lines,"getelementptr i32, ptr "+addr+", i64 "+(k+4));
            String x=op(p.lines,"load "+TYPE+", ptr "+left+", align 4");
            String y=op(p.lines,"load "+TYPE+", ptr "+right+", align 4");
            String index=op(p.lines,"add "+TYPE+" "+counter+", <i32 "+k+", i32 "+(k+2)+", i32 "+(k+4)+", i32 "+(k+6)+">");
            p.prepared=Map.of(loaded[0],shuffle(p.lines,x,y,0,2),loaded[1],shuffle(p.lines,x,y,1,2),loop.index(),index);
            if (!p.emitPack(iv,k,accum,true) || accum.containsValue(null)) return false;
            if (stored[0]!=null) {
                String even=p.vector(stored[0]),odd=p.vector(stored[1]);
                if (even==null || odd==null) return false;
                String lo=interleave(p.lines,even,odd,0),hi=interleave(p.lines,even,odd,2);
                p.lines.add("store "+TYPE+" "+lo+", ptr "+left+", align 4");
                p.lines.add("store "+TYPE+" "+hi+", ptr "+right+", align 4");
            }
        }
        String threshold=op(p.setup,"sub i32 "+loop.limit()+", "+distance);
        String safe=op(p.setup,"icmp ule i32 "+threshold+", "+(upper-distance));
        String enough=op(p.setup,"icmp ule i32 "+loop.start()+", "+threshold);
        String go=op(p.setup,"and i1 "+safe+", "+enough);
        String next=op(p.lines,"add i32 "+iv+", "+width);
        String again=op(p.lines,"icmp ule i32 "+next+", "+threshold);
        BasicBlock chunk=new BasicBlock("p6pairs"+ir.optimizedName().substring(6));
        BasicBlock done=new BasicBlock("p6fold"+ir.optimizedName().substring(6));
        Map<String,String> tail=new LinkedHashMap<>();
        tail.put(loop.index(),next);
        chunk.lines.add(iv+" = phi i32 [ "+loop.start()+", %"+loop.before().name+" ], [ "+next+", %"+chunk.name+" ]");
        for (String key:seeds.keySet()) {
            chunk.lines.add(seeds.get(key)+" = phi "+TYPE+" [ zeroinitializer, %"+loop.before().name+" ], [ "+
                    accum.get(key)+", %"+chunk.name+" ]");
            String delta=ir.horizontal(done.lines,"add",accum.get(key));
            tail.put(key,op(done.lines,"add i32 "+loop.initial().get(key)+", "+delta));
        }
        chunk.lines.addAll(p.lines);
        chunk.lines.add("br i1 "+again+", label %"+chunk.name+", label %"+done.name);
        done.lines.add("br label %"+loop.head().name);
        List<String> pre=loop.before().lines;
        pre.remove(pre.size()-1);
        pre.addAll(p.setup);
        pre.add("br i1 "+go+", label %"+chunk.name+", label %"+loop.head().name);
        int j=0;
        for (String k:loop.initial().keySet()) {
            List<String> h=loop.head().lines;
            h.set(j,h.get(j)+", [ "+tail.get(k)+", %"+done.name+" ]");
            j++;
        }
        blocks.put(chunk.name,chunk);
        blocks.put(done.name,done);
        return true;
    }
}

final class PeriodicMap {
    private static final Pattern VARIABLE=Pattern.compile("%[A-Za-z_.$][A-Za-z0-9_.$]*");
    private record Term(boolean subtract,String operand) {}
    final String state;
    final Map<String,String> inputs=new HashMap<>();
    private final List<Term> terms=new ArrayList<>();
    private final IRGenerator ir;
    private String multiplier="1";
    private String product,numerator,coefficient;
    private int modulus;

    private PeriodicMap(IRGenerator ir,String state) { this.ir=ir;this.state=state; }

    static void tryFold(IRGenerator ir,Map<String,BasicBlock> blocks,Loop l) {
        if (l.initial().size()!=2 || l.instructions().size()>32 || l.initial().containsValue("undef")
                || constant(l.start())==null || l.limit().equals("undef")) return;
        String key=l.initial().keySet().stream().filter(k->!k.equals(l.index())).findFirst().orElseThrow();
        String last=l.next().get(key);
        if (l.instructions().stream().noneMatch(s->s.startsWith(last+" = srem i32 "))) return;

        if (ModularRecurrence.analyze(l.index(),l.initial(),l.next(),l.instructions())!=null) return;
        PeriodicMap plan=new PeriodicMap(ir,key);
        if (plan.match(l,last,false)) new CycleReduction(ir).run(blocks,l,l.head(),null,plan);
    }

    static PeriodicMap forOrbit(IRGenerator ir,Loop l,String key) {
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

    private String op(BasicBlock b,String rhs) { return ir.appendInstruction(b.lines,rhs); }

    String observe(BasicBlock anchor,BasicBlock cycle,BasicBlock verify,
                   Map<String,String> saved,Map<String,String> names) {
        String a=renameValues(multiplier,names);
        String acc=ir.optimizedName();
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
        String prior=ir.optimizedName();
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
        return ir.repeatPeriodic(power,from,tail,times,current,coefficient,bias,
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
            String product=ir.optimizedName();
            String wide=op(cycle,"mul i64 "+product+", "+wa);
            String step=op(cycle,"urem i64 "+wide+", "+modulus);
            cycle.lines.add(0,product+" = phi i64 [ 1, %"+l.before().name+" ], [ "+step+", %"+cycle.name+" ]");
            coefficient=op(cycle,"trunc i64 "+step+" to i32");
        }
        String proceed=op(cycle,"and i1 "+more+", "+ok);
        BasicBlock check=new BasicBlock("p6verify"+ir.optimizedName().substring(6));
        cycle.lines.add("br i1 "+proceed+", label %"+cycle.name+", label %"+check.name);
        check.lines.add("br i1 "+ok+", label %"+done.name+", label %"+fallback);
        blocks.put(check.name,check);
        return coefficient;
    }

    String apply(BasicBlock done,BasicBlock power,BasicBlock tail,String times,
                 String initial,String a,String b) {
        return ir.repeatPeriodic(power,done,tail,times,initial,a,b,Integer.toString(modulus));
    }
}

final class PeriodicRuns {
    private final IRGenerator ir;
    PeriodicRuns(IRGenerator ir) { this.ir=ir; }
    private String op(BasicBlock b,String rhs) { return ir.appendInstruction(b.lines,rhs); }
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
            String fresh=ir.appendInstruction(code,renameValues(entry.getValue(),substitutions));
            substitutions.put(entry.getKey(),fresh);
            varying.remove(entry.getKey());
        }
        if (accumulator!=null && (coefficients.getOrDefault(update,0)!=1 || !substitutions.containsKey(update))) return false;
        String delta=update==null?null:substitutions.get(update);
        BasicBlock batch=new BasicBlock("p6run"+ir.optimizedName().substring(1));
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

final class PhaseBatch {
    private final IRGenerator ir;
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

    PhaseBatch(IRGenerator ir,Loop loop) { this.ir=ir; l=loop; }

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

    private String op(String rhs) { return ir.appendInstruction(code,rhs); }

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
        BasicBlock group=new BasicBlock("p6events"+ir.optimizedName().substring(6));
        for (String k:l.initial().keySet()) current.put(k,ir.optimizedName());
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
        String go=ir.appendInstruction(pre,"icmp sge i32 "+l.limit()+", "+(first+period));

        for (Sum s:sums) if (s.modulus!=0) {
            int bound=s.modulus-1;
            String x=ir.appendInstruction(pre,"add i32 "+l.initial().get(s.name)+", "+bound);
            String ok=ir.appendInstruction(pre,"icmp ule i32 "+x+", "+(int)(2L*bound));
            go=ir.appendInstruction(pre,"and i1 "+go+", "+ok);
        }
        String last=ir.appendInstruction(pre,"sub i32 "+l.limit()+", "+period);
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
        for (String k:before.keySet()) step.put(k,ir.optimizedName());
        for (String k:defs.keySet()) step.put(k,ir.optimizedName());
        int row=0;
        for (String k:before.keySet()) {
            String after=k.equals(l.index())?end:ir.optimizedName();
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
        String again=ir.appendInstruction(scalar.lines,"icmp ne i32 "+step.get(l.next().get(l.index()))+", "+end);
        scalar.lines.add("br i1 "+again+", label %"+scalar.name+", label %"+join.name);
        String more=ir.appendInstruction(join.lines,"icmp sle i32 "+end+", "+last);
        join.lines.add("br i1 "+more+", label %"+group.name+", label %"+fallback.name);
        for (BasicBlock b:List.of(group,scalar,join)) blocks.put(b.name,b);
    }
}

final class PointwiseStore {
    private final IRGenerator ir;
    private final Map<String,String> defs=new LinkedHashMap<>(),parts=new LinkedHashMap<>();
    private final Set<String> changing=new HashSet<>(),reads=new HashSet<>();
    private final Set<String> dead;
    private String type,array,link;
    private BasicBlock entry;
    PointwiseStore(IRGenerator ir,Set<String> dead) { this.ir=ir; this.dead=dead; }

    private boolean trace(String x,int depth) {
        if (x.equals(link) || parts.containsKey(x)) return true;
        if (depth>7 || changing.contains(x) || x.equals("undef") || x.equals("poison")) return false;
        String s=defs.get(x);
        if (s==null) return x.startsWith("%") || constant(x)!=null;
        if (s.startsWith("load i32, ptr ")) {
            String pointer=s.substring(14);
            Matcher p=ARRAY_GEP.matcher(defs.getOrDefault(pointer,""));
            if (!p.matches() || !type.equals(p.group(1)) || array.equals(p.group(2))
                    || !entry.lines.contains(p.group(2)+" = alloca "+type) || !p.group(3).equals(link)) return false;
            parts.put(pointer,defs.get(pointer));
            reads.add(x);
        } else {
            Matcher m=BINARY.matcher(s);
            if (m.matches()) {
                if (!Set.of("add","sub","mul").contains(m.group(1))) {
                    Integer d=constant(m.group(3));
                    if (!(m.group(1).equals("srem") || m.group(1).equals("sdiv")) || d==null || d<2) return false;
                }
            } else {
                m=COMPARE.matcher(s);
                if (!m.matches()) return false;
            }
            if (!trace(m.group(2),depth+1) || !trace(m.group(3),depth+1)) return false;
        }
        parts.put(x,s);
        return true;
    }

    boolean run(Map<String,BasicBlock> blocks,BasicBlock head) {
        entry=blocks.get("entry");
        Matcher gate=COND.matcher(terminator(head));
        if (!gate.matches() || head.predecessors.size()!=2 || head.lines.size()<3) return false;
        BasicBlock body=blocks.get(gate.group(2)),end=blocks.get(gate.group(3));
        if (body==end || body==head || end==head || body.predecessors.size()!=1 || end.predecessors.size()!=1
                || !terminator(body).equals("br label %"+head.name) || body.lines.size()>55
                || !terminator(end).startsWith("ret i32 ") || !head.predecessors.contains(body)) return false;
        BasicBlock before=head.predecessors.get(head.predecessors.get(0)==body?1:0);
        if (before==head || !terminator(before).equals("br label %"+head.name)) return false;

        for (String line:head.lines.subList(0,head.lines.size()-1)) {
            int at=line.indexOf(" = ");
            if (at<1) return false;
            String key=line.substring(0,at);
            if (!line.contains(" = phi i32 ") && !line.startsWith(gate.group(1)+" = icmp ")) return false;
            changing.add(key);
        }
        String choice=null,value=null;
        for (String line:body.lines) {
            if (line.contains("call ") || line.contains("atomic") || line.contains("volatile")
                    || line.contains(" = phi ") || line.contains("alloca ")) return false;
            int at=line.indexOf(" = ");
            if (at>0) defs.put(line.substring(0,at),line.substring(at+3));
            else if (!line.startsWith("br ")) {
                Matcher store=WRITE32.matcher(line);
                if (choice!=null || !store.matches()) return false;
                choice=store.group(2);
                value=store.group(1);
            }
        }
        if (choice==null) return false;
        Matcher select=POINTER_CHOICE.matcher(choice+" = "+defs.get(choice));
        if (!select.matches()) return false;
        boolean active=dead.contains(select.group(4));
        if (!dead.contains(select.group(active?4:3))) return false;
        String target=select.group(active?3:4);
        Matcher ptr=ARRAY_GEP.matcher(defs.getOrDefault(target,""));
        if (!ptr.matches()) return false;
        array=ptr.group(2); type=ptr.group(1); link=ptr.group(3);
        Integer size=constant(type.substring(1,type.indexOf(' ')));
        if (size==null || size<32 || size>32768 || !entry.lines.contains(array+" = alloca "+type)) return false;
        String load=defs.getOrDefault(link,"");
        if (!load.startsWith("load i32, ptr ")) return false;
        String address=load.substring(14);
        Matcher at=ARRAY_GEP.matcher(defs.getOrDefault(address,""));
        if (!at.matches() || !at.group(2).equals(array) || !at.group(1).equals(type)) return false;
        String current=at.group(3);
        Integer seed=null;
        for (String line:head.lines) if (line.startsWith(current+" = phi i32 ")) {
            if (!link.equals(edgeValue(line,body.name))) return false;
            String initial=edgeValue(line,before.name);
            if (initial!=null) seed=constant(initial);
        }
        if (seed==null || seed<0 || seed>=size) return false;
        String condition=select.group(2);
        if (!trace(condition,0) || !trace(value,0) || reads.isEmpty()) return false;

        Map<String,String> cells=new HashMap<>();
        for (BasicBlock b:blocks.values()) for (String line:b.lines) {
            int i=line.indexOf(" = ");
            if (i<0) continue;
            Matcher p=ARRAY_GEP.matcher(line.substring(i+3));
            if (p.matches() && p.group(2).equals(array) && p.group(1).equals(type))
                cells.put(line.substring(0,i),p.group(3));
        }
        Set<String> outs=new HashSet<>();
        for (BasicBlock b:blocks.values()) for (String line:b.lines) {
            int i=line.indexOf(" = ");
            String name=i<0?"":line.substring(0,i);
            Matcher m=REGISTER.matcher(i<0?line:line.substring(i+3));
            while (m.find()) {
                String u=m.group();
                if (u.equals(array) && !cells.containsKey(name)) return false;
                if (u.equals(choice) && !(b==body && line.equals("store i32 "+value+", ptr "+choice))) return false;
                if (!cells.containsKey(u)) continue;
                Matcher l=READ32.matcher(line),s=WRITE32.matcher(line);
                if (b==body) {
                    if (!(u.equals(address) && name.equals(link) || u.equals(target) && name.equals(choice))) return false;
                } else if (b==end) {
                    if (!l.matches() || !cells.get(u).equals(current) || !l.group(2).equals(u)) return false;
                    outs.add(name);
                } else if (b==head || !((l.matches() && l.group(2).equals(u)) ||
                        (s.matches() && s.group(2).equals(u)))) return false;
            }
        }

        apply(blocks,head,before,body,end,seed,size,target,condition,value,active,outs);
        return true;
    }
    private String op(BasicBlock b,String rhs) {return ir.appendInstruction(b.lines,rhs);}
    private void apply(Map<String,BasicBlock> blocks,BasicBlock head,BasicBlock before,
                       BasicBlock body,BasicBlock end,int seed,int size,String target,
                       String condition,String value,boolean active,Set<String> outs) {
        String ptr="getelementptr "+type+", ptr "+array+", i32 0, i32 ";
        before.lines.remove(before.lines.size()-1);
        String initial=op(before,"load i32, ptr "+op(before,ptr+seed));
        BasicBlock fill=new BasicBlock("p6transform"+ir.optimizedName().substring(6));
        before.lines.add("br label %"+fill.name);
        String inc=ir.optimizedName();
        String i=op(fill,"phi i32 [ 0, %"+before.name+" ], [ "+inc+", %"+fill.name+" ]");
        Map<String,String> names=new LinkedHashMap<>();
        names.put(link,i);

        for (var e:parts.entrySet()) {
            String v=op(fill,renameValues(e.getValue(),names));
            if (reads.contains(e.getKey())) v=op(fill,"freeze i32 "+v);
            names.put(e.getKey(),v);
        }
        String ok=op(fill,"freeze i1 "+renameValues(condition,names));
        String v=op(fill,"freeze i32 "+renameValues(value,names));
        String p=op(fill,ptr+i);
        String old=op(fill,"freeze i32 "+op(fill,"load i32, ptr "+p));
        String result=op(fill,"select i1 "+ok+", i32 "+(active?v:old)+", i32 "+(active?old:v));
        fill.lines.add("store i32 "+result+", ptr "+p);
        fill.lines.add(inc+" = add i32 "+i+", 1");
        String more=op(fill,"icmp slt i32 "+inc+", "+size);

        BasicBlock ready=new BasicBlock("p6prepared"+ir.optimizedName().substring(6));
        fill.lines.add("br i1 "+more+", label %"+fill.name+", label %"+ready.name);
        ready.lines.add("br label %"+head.name);
        blocks.put(fill.name,fill);
        blocks.put(ready.name,ready);
        String next=ir.optimizedName();
        body.lines.removeIf(line->line.startsWith(link+" = ") || line.startsWith("store i32 "));
        String lookup=ir.optimizedName();
        body.lines.add(0,lookup+" = "+ptr+link);
        body.lines.add(1,next+" = load i32, ptr "+lookup);
        for (int j=0;j<head.lines.size();j++) {
            String line=head.lines.get(j);
            if (line.contains(" = phi ")) head.lines.set(j,line.replace(", %"+before.name+" ]",", %"+ready.name+" ]"));
        }
        head.lines.add(0,link+" = phi i32 [ "+initial+", %"+ready.name+" ], [ "+next+", %"+body.name+" ]");
        for (int j=0;j<end.lines.size();j++) {
            String line=end.lines.get(j);
            int at=line.indexOf(" = ");
            if (at>0 && outs.contains(line.substring(0,at)))
                end.lines.set(j,line.substring(0,at)+" = add i32 "+link+", 0");
        }
    }
}

final class PrefixGuard {
    private static final String V="<4 x i32>",MASK="<4 x i1>";
    private final IRGenerator ir;
    private final Set<String> slice=new HashSet<>();
    private final List<String> raw=new ArrayList<>(),result=new ArrayList<>();
    PrefixGuard(IRGenerator ir) { this.ir=ir; }
    void add(String input,String output,List<String> operations) {
        raw.add(input);
        result.add(output);
        slice.addAll(operations);
    }

    private boolean direct(Loop loop) {

        String ptr=null;
        int stores=0;
        for (String line:loop.instructions()) {
            Matcher read=READ32.matcher(line),write=WRITE32.matcher(line);
            if (read.matches()) {
                if (ptr!=null || stores!=0) return false;
                ptr=read.group(2);
            } else if (write.matches()) {
                if (ptr==null || !ptr.equals(write.group(2)) || ++stores!=1) return false;
            } else if (line.contains("call ") || line.contains("load ") || line.startsWith("store ")) return false;
        }
        if (ptr==null || stores!=1) return false;
        for (String line:loop.instructions()) if (line.startsWith(ptr+" = ")) {
            Matcher p=ARRAY_GEP.matcher(line.substring(ptr.length()+3));
            return p.matches() && p.group(3).equals(loop.index());
        }
        return false;
    }

    boolean branch(Map<String,BasicBlock> blocks,Loop loop,BasicBlock fast,String seed,String op,boolean reverse) {
        if (raw.size()<4 || seed==null || !(op.equals("sgt") || op.equals("slt")) || !direct(loop)) return false;
        BasicBlock cold=new BasicBlock("p6rise"+ir.optimizedName().substring(6));
        BasicBlock join=new BasicBlock("p6carry"+ir.optimizedName().substring(6));
        Map<String,String> remap=new LinkedHashMap<>();
        for (String name:result) remap.put(name,ir.optimizedName());
        List<String> test=new ArrayList<>(),rest=new ArrayList<>();
        Set<String> reads=new HashSet<>(),defined=new HashSet<>(),ready=new HashSet<>();
        for (String line:fast.lines) {
            int k=line.indexOf(" = ");
            if (k>0) defined.add(line.substring(0,k));
        }
        int writes=0;
        for (String line:fast.lines) {
            if (slice.contains(line)) {
                cold.lines.add(renameValues(line,remap));
                continue;
            }
            int k=line.indexOf(" = ");
            if (line.contains(" = phi ")) {
                test.add(line.replace(", %"+fast.name+" ]",", %"+join.name+" ]"));
                ready.add(line.substring(0,k));
            } else if (line.contains(" = getelementptr ") || line.contains(" = load "+V+", ptr ")) {
                Matcher used=REGISTER.matcher(line.substring(k+3));
                while (used.find()) if (defined.contains(used.group()) && !ready.contains(used.group())) return false;
                String name=line.substring(0,k);
                if (line.contains(" = load ")) reads.add(name);
                ready.add(name);
                test.add(line);
            } else {
                if (line.startsWith("store "+V+" ")) writes++;
                else if (line.startsWith("store ") || line.contains(" = load ") || line.contains("call ")) return false;
                rest.add(line);
            }
        }
        if (writes!=result.size() || reads.size()!=result.size() || !reads.containsAll(raw)) return false;
        String last=reverse?"zeroinitializer":"<i32 3, i32 3, i32 3, i32 3>";
        String prior=ir.appendInstruction(test,"shufflevector "+V+" "+seed+", "+V+" poison, "+V+" "+last);
        String mask=null;
        for (String operand:raw) {
            String hit=ir.appendInstruction(test,"icmp "+op+" "+V+" "+operand+", "+prior);
            mask=mask==null?hit:ir.appendInstruction(test,"or "+MASK+" "+mask+", "+hit);
        }
        String bits=ir.appendInstruction(test,"bitcast "+MASK+" "+mask+" to i4");
        String valid=ir.appendInstruction(test,"freeze i4 "+bits);
        String any=ir.appendInstruction(test,"icmp ne i4 "+valid+", 0");
        test.add("br i1 "+any+", label %"+cold.name+", label %"+join.name);
        cold.lines.add("br label %"+join.name);
        for (String v:result) join.lines.add(v+" = phi "+V+" [ "+prior+", %"+fast.name+
                " ], [ "+remap.get(v)+", %"+cold.name+" ]");
        join.lines.addAll(rest);
        fast.lines=test;
        Map<String,BasicBlock> order=new LinkedHashMap<>();
        for (BasicBlock b:blocks.values()) {
            order.put(b.name,b);
            if (b==fast) {
                order.put(cold.name,cold);
                order.put(join.name,join);
            }
        }
        blocks.clear();
        blocks.putAll(order);
        return true;
    }
}

final class ProvenRead {
    private static final Pattern ARRAY=Pattern.compile("(%\\w+) = alloca \\[(\\d+) x i32\\]");
    private static final Pattern AT=Pattern.compile("(%\\w+) = getelementptr \\[(\\d+) x i32\\], ptr (%\\w+), i32 0, i32 (%\\w+)");
    private record Address(String index,int size) {}
    private final Map<String,Integer> arrays=new HashMap<>();
    private static final Pattern USE=Pattern.compile("%[\\w.$]+");
    private final Map<String,BasicBlock> blocks;

    ProvenRead(Map<String,BasicBlock> blocks) {
        this.blocks=blocks;
        if (blocks==null) return;
        BasicBlock entry=blocks.get("entry");
        if (entry!=null) for (String line:entry.lines) {
            Matcher m=ARRAY.matcher(line);
            if (!m.matches()) continue;
            Integer size=constant(m.group(2));
            if (size!=null && size>0) arrays.put(m.group(1),size);
        }
    }

    private void collect(Map<String,Address> locations,String line) {
        Matcher m=AT.matcher(line);
        if (!m.matches()) return;
        Integer size=arrays.get(m.group(3));
        if (size!=null && size.equals(constant(m.group(2))))
            locations.put(m.group(1),new Address(m.group(4),size));
    }

    boolean slowFeedback(BasicBlock arm) {
        if (arm.predecessors.size()!=1 || !terminator(arm).startsWith("br label %")) return false;
        BasicBlock parent=arm.predecessors.get(0);
        if (parent.predecessors.size()!=1) return false;
        BasicBlock head=parent.predecessors.get(0);
        BasicBlock join=blocks.get(terminator(arm).substring(10));
        if (!terminator(join).equals("br label %"+head.name)) return false;
        Matcher branch=COND.matcher(terminator(parent));
        if (!branch.matches()) return false;
        BasicBlock other=blocks.get(branch.group(branch.group(2).equals(arm.name)?3:2));
        for (String line:other.lines) if (READ32.matcher(line).matches()) return false;
        String prefix=branch.group(1)+" = ";
        for (String line:parent.lines) {
            if (!line.startsWith(prefix)) continue;
            Matcher cmp=COMPARE.matcher(line.substring(prefix.length()));
            if (!cmp.matches()) return false;
            Set<String> next=new HashSet<>();
            for (String phi:head.lines) {
                int at=phi.indexOf(" = phi i32 ");
                if (at<0) break;
                String x=phi.substring(0,at);
                if (cmp.group(2).equals(x) || cmp.group(3).equals(x)) {
                    String target=edgeValue(phi,join.name);
                    if (target!=null) next.add(target);
                }
            }
            return !next.isEmpty() && feedsDivisions(arm,next);
        }
        return false;
    }

    boolean feedsDivisions(BasicBlock arm) {
        return feedsDivisions(arm,null);
    }

    private boolean feedsDivisions(BasicBlock arm,Set<String> targets) {
        String end=terminator(arm);
        if (!end.startsWith("br label %")) return false;
        BasicBlock join=blocks.get(end.substring(10));
        Map<String,Integer> depth=new HashMap<>();
        for (String line:join.lines) {
            int eq=line.indexOf(" = ");
            if (eq<0) continue;
            String rhs=line.substring(eq+3);
            int d=rhs.startsWith("phi i32 ")?0:-1;
            Matcher m=USE.matcher(rhs);
            while (m.find()) d=Math.max(d,depth.getOrDefault(m.group(),-1));
            if (d<0) continue;
            if (rhs.startsWith("srem ") || rhs.startsWith("sdiv ")) d++;
            if (d>=2 && (targets==null || targets.contains(line.substring(0,eq)))) return true;
            depth.put(line.substring(0,eq),d);
        }
        return false;
    }

    String substitute(BasicBlock arm,String ptr) {
        if (arm.lines.size()>5) return null;
        Map<String,String> base=new LinkedHashMap<>();
        String root=null;
        for (String line:arm.lines) {
            Matcher p=AT.matcher(line);
            if (p.matches() && p.group(1).equals(ptr)) root=p.group(3);
        }
        if (root==null) return null;
        for (String line:arm.predecessors.get(0).lines) {
            Matcher p=AT.matcher(line),r=READ32.matcher(line);
            if (p.matches()) base.put(p.group(1),p.group(3));
            if (r.matches() && root.equals(base.get(r.group(2)))) return r.group(2);
        }
        return null;
    }

    boolean permits(BasicBlock arm,String ptr) {
        if (arrays.isEmpty()) return false;
        Map<String,Address> locations=new HashMap<>();
        Map<String,Integer> sizes=new HashMap<>();
        for (String line:arm.predecessors.get(0).lines) {
            collect(locations,line);
            Matcher r=READ32.matcher(line),w=WRITE32.matcher(line);
            if (!r.matches() && !w.matches()) continue;
            Address addr=locations.get(r.matches()?r.group(2):w.group(2));
            if (addr!=null) sizes.merge(addr.index,addr.size,Math::min);
        }
        for (String line:arm.lines) collect(locations,line);
        Address target=locations.get(ptr);
        if (target==null || sizes.isEmpty()) return false;
        if (sizes.containsKey(target.index)) return sizes.get(target.index)<=target.size;

        Map<String,Span> ranges=new HashMap<>();
        sizes.forEach((x,n)->ranges.put(x,new Span(0,n-1)));
        for (String line:arm.lines) {
            int at=line.indexOf(" = ");
            if (at<0) continue;
            String rhs=line.substring(at+3);
            Matcher op=BINARY.matcher(rhs);
            if (!op.matches()) continue;
            String a=op.group(2),b=op.group(3);
            if ((!ranges.containsKey(a) && constant(a)==null) ||
                    (!ranges.containsKey(b) && constant(b)==null)) continue;
            Span range=Span.infer(ranges,rhs);
            if (range!=Span.FULL) ranges.put(line.substring(0,at),range);
        }
        Span result=ranges.get(target.index);
        return result!=null && result.lo()>=0 && result.hi()<target.size;
    }
}

final class QuotientRuns {
    private final IRGenerator ir;
    QuotientRuns(IRGenerator ir) { this.ir=ir; }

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
            partial.add(ir.appendInstruction(code,"sdiv i32 "+x+", "+m));
        String end=next.get(x);
        code.add(end+" = sdiv i32 "+x+", "+power);
        while (partial.size()>1) {
            List<String> merged=new ArrayList<>();
            for (int j=0;j<partial.size();j+=2) {
                String v=partial.get(j);
                if (j+1<partial.size()) v=ir.appendInstruction(code,"add i32 "+v+", "+partial.get(j+1));
                merged.add(v);
            }
            partial=merged;
        }
        String middle=partial.get(0), delta;
        if (residue) {

            String a=ir.appendInstruction(code,"mul i32 "+middle+", "+(d-1));
            String b=ir.appendInstruction(code,"mul i32 "+end+", "+d);
            String t=ir.appendInstruction(code,"sub i32 "+x+", "+a);
            delta=ir.appendInstruction(code,"sub i32 "+t+", "+b);
        } else delta=ir.appendInstruction(code,"add i32 "+middle+", "+term);
        code.add(next.get(sum)+" = "+add.group(1)+" i32 "+sum+", "+delta);
        code.add(terminator(body));
        body.lines=code;
    }
}

final class RankedExtremum {
    private static final Pattern GEP=Pattern.compile("getelementptr (\\[(\\d+) x i32\\]), ptr (\\S+), i32 0, i32 (\\S+)");
    private final IRGenerator ir;
    private final Loop loop;
    private final Winner best;
    private final boolean reverse,max,invert;
    private final int count,shift,mask;
    private int origin,bits,lanes;
    private String vec,wide,flags,element,base,object;
    private List<String> out;

    RankedExtremum(IRGenerator ir,Loop loop,Winner best,boolean reverse,int count) {
        this.ir=ir;
        this.loop=loop;
        this.best=best;
        this.reverse=reverse;
        this.count=count;
        max=best.predicate().equals("sgt");

        invert=max!=(reverse!=best.last());
        shift=32-Integer.numberOfLeadingZeros(count-1);
        mask=(1<<shift)-1;
    }

    private String op(String rhs) { return ir.appendInstruction(out,rhs); }
    private String sequence(int start,int step,String type) {
        StringJoiner list=new StringJoiner(", ","<",">");
        for (int i=0;i<lanes;i++) list.add(type+" "+(start+step*i));
        return list.toString();
    }
    private String fill(int value) { return sequence(value,0,element); }
    private String ranks(int offset) {
        return sequence(invert?mask-offset:offset,invert?-1:1,element);
    }
    private String better(String a,String b) {
        String take=op("icmp "+best.predicate()+" "+vec+" "+a+", "+b);
        return op("select "+flags+" "+take+", "+vec+" "+a+", "+vec+" "+b);
    }
    private String reduce(List<String> items) {
        while (items.size()>1) {
            List<String> next=new ArrayList<>();
            for (int i=0;i<items.size();i+=2) next.add(i+1==items.size()?items.get(i):better(items.get(i),items.get(i+1)));
            items=next;
        }
        return items.get(0);
    }
    private String address(String index) {
        return op("getelementptr "+object+", ptr "+base+", i32 0, i32 "+index);
    }
    private String key(String p,String rank) {
        String x=op("load "+wide+", ptr "+p+", align 4");
        if (bits<32) x=op("trunc "+wide+" "+x+" to "+vec);
        String high=op("shl "+vec+" "+x+", "+fill(shift));
        return op("or "+vec+" "+high+", "+rank);
    }
    private String vectorLoop(int group,int limit) {
        BasicBlock before=loop.before(), body=loop.body();
        String iv=ir.optimizedName(),next=ir.optimizedName();
        String k=ir.optimizedName(),more=ir.optimizedName();
        String acc=ir.optimizedName(),carry=ir.optimizedName();
        String initial=fill(max?-(1<<(bits-1)):(1<<(bits-1))-1);
        out=new ArrayList<>();
        out.add(iv+" = phi i32 [ "+origin+", %"+before.name+" ], [ "+next+", %"+body.name+" ]");
        out.add(k+" = phi "+vec+" [ "+ranks(0)+", %"+before.name+" ], [ "+more+", %"+body.name+" ]");
        out.add(acc+" = phi "+vec+" [ "+initial+", %"+before.name+" ], [ "+carry+", %"+body.name+" ]");
        String ptr=address(iv);
        List<String> keys=new ArrayList<>();
        for (int i=0;i<group;i+=lanes) {
            String p=i==0?ptr:op("getelementptr i32, ptr "+ptr+", i64 "+i);
            String rank=i==0?k:op("add "+vec+" "+k+", "+fill(invert?-i:i));
            keys.add(key(p,rank));
        }
        String candidate=reduce(keys);
        String take=op("icmp "+best.predicate()+" "+vec+" "+candidate+", "+acc);
        out.add(carry+" = select "+flags+" "+take+", "+vec+" "+candidate+", "+vec+" "+acc);
        out.add(more+" = add "+vec+" "+k+", "+fill(invert?-group:group));
        out.add(next+" = add i32 "+iv+", "+group);
        String repeat=op("icmp slt i32 "+next+", "+(origin+limit));
        out.add("br i1 "+repeat+", label %"+body.name+", label %"+loop.head().name);
        body.lines=out;
        before.lines.set(before.lines.size()-1,"br label %"+body.name);
        return carry;
    }

    private String horizontal(String winner) {
        for (int step=lanes/2;step!=0;step/=2) {
            StringJoiner permutation=new StringJoiner(", ","<",">");
            for (int i=0;i<lanes;i++) permutation.add("i32 "+(i^step));
            String swapped=op("shufflevector "+vec+" "+winner+", "+vec+" poison, "+wide+" "+permutation);
            winner=better(winner,swapped);
        }
        String packed=op("extractelement "+vec+" "+winner+", i32 0");
        if (bits<32) packed=op("sext "+element+" "+packed+" to i32");
        return packed;
    }

    static boolean interval(IRGenerator ir,Map<String,BasicBlock> blocks,Loop loop,Winner w,
                            boolean reverse,boolean inclusive,Map<String,Span> domains) {
        if (!terminator(loop.before()).equals("br label %"+loop.head().name)) return false;
        Span scores=domains.get(w.candidate());
        if (scores==null) return false;
        String address=null;
        for (String line:loop.instructions()) {
            Matcher load=READ32.matcher(line);
            if (load.matches() && load.group(1).equals(w.candidate())) address=load.group(2);
        }
        if (address==null) return false;
        for (String line:loop.instructions()) if (line.startsWith(address+" = ")) {
            Matcher a=GEP.matcher(line.substring(address.length()+3));
            if (!a.matches() || !a.group(4).equals(loop.index())) return false;
            Integer capacity=constant(a.group(2));
            if (capacity==null || capacity<32 || capacity>(1<<30)) return false;
            RankedExtremum r=new RankedExtremum(ir,loop,w,reverse,capacity);
            long half=1L<<(31-r.shift);
            if (scores.lo() < -half || scores.hi()>=half) return false;
            r.object=a.group(1);
            r.base=a.group(3);
            r.dynamic(blocks,inclusive);
            return true;
        }
        return false;
    }

    private void dynamic(Map<String,BasicBlock> blocks,boolean inclusive) {
        bits=32; lanes=4; element="i32";
        vec=wide="<4 x i32>"; flags="<4 x i1>";
        BasicBlock enter=loop.before(),head=loop.head();
        BasicBlock body=new BasicBlock("p6ranks"+ir.optimizedName().substring(6));
        BasicBlock finish=new BasicBlock("p6keys"+ir.optimizedName().substring(6));
        out=enter.lines;
        out.remove(out.size()-1);
        int group=32,delta=reverse?-group:group;
        String to=loop.limit();

        if (!inclusive) to=op("add i32 "+to+", "+(reverse?1:-1));
        String start=loop.start();
        String low=reverse?to:start,high=reverse?start:to;
        String validLow=op("icmp ult i32 "+low+", "+count);
        String validHigh=op("icmp ult i32 "+high+", "+count);
        String valid=op("and i1 "+validLow+", "+validHigh);
        String length=op("sub i32 "+high+", "+low);
        String enough=op("icmp sge i32 "+length+", "+(group-1));
        String run=op("and i1 "+valid+", "+enough);
        String first=reverse?op("sub i32 "+high+", "+(group-1)):low;
        String end=reverse?low:op("sub i32 "+high+", "+(group-1));
        String rank=ir.splat(out,first);
        rank=op("add "+vec+" "+rank+", "+sequence(0,1,element));
        if (invert) rank=op("xor "+vec+" "+rank+", "+fill(mask));
        out.add("br i1 "+run+", label %"+body.name+", label %"+head.name);
        out=body.lines;
        String index=ir.optimizedName(),inc=ir.optimizedName();
        String pos=ir.optimizedName(),next=ir.optimizedName();
        String acc=ir.optimizedName(),carry=ir.optimizedName();
        String initial=fill(max?Integer.MIN_VALUE:Integer.MAX_VALUE);
        out.add(index+" = phi i32 [ "+first+", %"+enter.name+" ], [ "+inc+", %"+body.name+" ]");
        out.add(pos+" = phi "+vec+" [ "+rank+", %"+enter.name+" ], [ "+next+", %"+body.name+" ]");
        out.add(acc+" = phi "+vec+" [ "+initial+", %"+enter.name+" ], [ "+carry+", %"+body.name+" ]");
        String ptr=address(index);
        List<String> keys=new ArrayList<>();
        for (int i=0;i<group;i+=lanes) {
            String p=i==0?ptr:op("getelementptr i32, ptr "+ptr+", i64 "+i);
            String k=i==0?pos:op("add "+vec+" "+pos+", "+fill(invert?-i:i));
            keys.add(key(p,k));
        }
        String candidate=reduce(keys);
        String take=op("icmp "+best.predicate()+" "+vec+" "+candidate+", "+acc);
        out.add(carry+" = select "+flags+" "+take+", "+vec+" "+candidate+", "+vec+" "+acc);
        out.add(next+" = add "+vec+" "+pos+", "+fill(invert?-delta:delta));
        out.add(inc+" = add i32 "+index+", "+delta);
        String more=op("icmp "+(reverse?"sge":"sle")+" i32 "+inc+", "+end);
        out.add("br i1 "+more+", label %"+body.name+", label %"+finish.name);
        out=finish.lines;
        String winner=carry;

        String last=reverse?low:end;
        String finalRank=ir.splat(out,last);
        finalRank=op("add "+vec+" "+finalRank+", "+sequence(0,1,element));
        if (invert) finalRank=op("xor "+vec+" "+finalRank+", "+fill(mask));
        String basePtr=address(last);
        List<String> extras=new ArrayList<>();
        extras.add(winner);
        for (int i=0;i<group;i+=lanes) {
            String a=i==0?basePtr:op("getelementptr i32, ptr "+basePtr+", i64 "+i);
            String k=i==0?finalRank:op("add "+vec+" "+finalRank+", "+fill(invert?-i:i));
            extras.add(key(a,k));
        }
        winner=reduce(extras);
        String resume=op("add i32 "+to+", "+(reverse?-1:1));
        String packed=horizontal(winner);
        String value=op("ashr i32 "+packed+", "+shift);
        String where=op("and i32 "+packed+", "+mask);
        if (invert) where=op("xor i32 "+where+", "+mask);
        String pred=best.last()?best.predicate().substring(0,2)+"e":best.predicate();
        String seed=loop.initial().get(best.value());
        String choose=op("icmp "+pred+" i32 "+value+", "+seed);
        String v=op("select i1 "+choose+", i32 "+value+", i32 "+seed);
        String p=op("select i1 "+choose+", i32 "+where+", i32 "+loop.initial().get(best.position()));
        out.add("br label %"+head.name);
        int i=0;
        for (String name:loop.initial().keySet()) {
            String result=name.equals(loop.index())?resume:name.equals(best.value())?v:p;
            head.lines.set(i,head.lines.get(i)+", [ "+result+", %"+finish.name+" ]");
            i++;
        }
        blocks.put(body.name,body);
        blocks.put(finish.name,finish);
    }

    boolean emit(Map<String,BasicBlock> blocks,Map<String,Span> ranges,CompactStorage compact) {
        if (shift>30 || !terminator(loop.before()).equals("br label %"+loop.head().name)) return false;
        Integer start=constant(loop.start());
        long low=reverse?(long)start-count+1:start;
        if (low<0 || low+count>Integer.MAX_VALUE) return false;
        origin=(int)low;
        String gep=null,ptr=null,value=null;

        for (String line:loop.instructions()) {
            int at=line.indexOf(" = ");
            if (at<0) return false;
            String rhs=line.substring(at+3);
            if (rhs.startsWith("getelementptr ")) {
                gep=line.substring(0,at);
                Matcher array=GEP.matcher(rhs);
                if (!array.matches() || !array.group(4).equals(loop.index())) return false;
                object=array.group(1);
                Integer capacity=constant(array.group(2));
                if (capacity==null || low+count>capacity) return false;
                base=array.group(3);
            } else {
                Matcher load=READ32.matcher(line);
                if (load.matches()) {
                    value=load.group(1);
                    ptr=load.group(2);
                }
            }
        }
        if (gep==null || !gep.equals(ptr)) return false;
        for (String line:loop.instructions()) if (line.startsWith(loop.next().get(best.value())+" = ")) {
            Matcher select=CHOICE.matcher(line.substring(line.indexOf(" = ")+3));
            if (!select.matches() || !(select.group(2).equals(value) || select.group(3).equals(value))) return false;
        }
        Span span=ranges.get(value);
        if (span==null) return false;
        int available=31-shift;
        long half=1L<<available;
        if (span.lo() < -half || span.hi()>=half) return false;
        long small=shift<16?1L<<(15-shift):0;
        bits=span.lo()>=-small && span.hi()<small?16:32;
        if (count<128/bits) bits=32;
        if (count<128/bits) return false;
        lanes=128/bits;
        element="i"+bits;
        vec="<"+lanes+" x "+element+">";
        wide="<"+lanes+" x i32>";
        flags="<"+lanes+" x i1>";
        Matcher branch=COND.matcher(terminator(loop.head()));
        if (!branch.matches()) return false;
        if (bits==16) compact.useHalfwords(base,object,span);
        int group=4*lanes;
        int done=count>group*2?count/group*group:0;
        List<String> vectors=new ArrayList<>();
        if (done>0) vectors.add(vectorLoop(group,done));
        else blocks.remove(loop.body().name);
        out=new ArrayList<>();

        for (int i=done;i<count;i+=lanes) {
            int pos=Math.min(i,count-lanes);
            vectors.add(key(address(Integer.toString(origin+pos)),ranks(pos)));
        }
        String winner=reduce(vectors);
        String packed=horizontal(winner);
        String v=op("ashr i32 "+packed+", "+shift);
        String index=op("and i32 "+packed+", "+mask);
        if (invert) index=op("xor i32 "+index+", "+mask);
        if (origin!=0) index=op("add i32 "+index+", "+origin);
        String pred=best.last()?best.predicate().substring(0,2)+"e":best.predicate();
        String initial=loop.initial().get(best.value());
        boolean displaced=ir.firstWins(loop,best);
        ir.forwardWinner(loop,best,blocks.get(branch.group(3)),displaced);
        if (displaced) {
            out.add(best.value()+" = add i32 "+v+", 0");
            out.add(best.position()+" = add i32 "+index+", 0");
        } else {
            String take=op("icmp "+pred+" i32 "+v+", "+initial);
            out.add(best.value()+" = select i1 "+take+", i32 "+v+", i32 "+initial);
            out.add(best.position()+" = select i1 "+take+", i32 "+index+", i32 "+loop.initial().get(best.position()));
        }
        out.add(loop.index()+" = add i32 0, "+(reverse?origin-1:origin+count));
        out.add(loop.head().lines.get(loop.head().lines.size()-2));
        out.add("br label %"+branch.group(3));
        loop.head().lines=out;
        return true;
    }
}

final class RecordStorage {
    private static final Pattern ADJACENT=Pattern.compile("(%\\w+) = getelementptr (%struct\\.\\w+), ptr (%\\w+), i64 -?\\d+");
    private final IRGenerator ir;
    private record Shape(String type,int rows,int columns) {}
    private record Member(String base,int field) {}
    private final Map<String,Shape> shapes=new LinkedHashMap<>();
    private final Map<Member,Span> ranges=new LinkedHashMap<>();
    RecordStorage(IRGenerator ir) { this.ir=ir; }

    void declare(Matcher decl,int count) {
        Integer length=constant(decl.group(2));
        if (length!=null && length>0 && count>0 && count<=64)
            shapes.put(decl.group(1),new Shape("%struct."+decl.group(3),length,count));
    }

    private final class View {
        final Map<String,String> items=new LinkedHashMap<>();
        final Map<String,Member> fields=new LinkedHashMap<>();
        final Map<String,String> origins=new LinkedHashMap<>();
        final Set<String> eligible=new LinkedHashSet<>(shapes.keySet());
        View(Map<String,BasicBlock> blocks) {
            for (BasicBlock b:blocks.values()) for (String s:b.lines) {
                Matcher item=RECORD_ITEM.matcher(s);
                if (item.matches() && shapes.containsKey(item.group(2)))
                    items.put(item.group(1),item.group(2));
            }
            for (BasicBlock b:blocks.values()) for (String s:b.lines) {
                Matcher step=ADJACENT.matcher(s);
                if (!step.matches()) continue;
                String base=items.get(step.group(3));
                if (base!=null && shapes.get(base).type.equals(step.group(2))) items.put(step.group(1),base);
            }
            for (BasicBlock b:blocks.values()) for (String s:b.lines) {
                Matcher member=RECORD_FIELD.matcher(s);
                if (member.matches() && items.containsKey(member.group(2))) {
                    String base=items.get(member.group(2));
                    origins.put(member.group(1),member.group(2));
                    Integer slot=constant(member.group(3));
                    if (slot==null || slot<0 || slot>=shapes.get(base).columns) eligible.remove(base);
                    else fields.put(member.group(1),new Member(base,slot));
                }
            }
            for (BasicBlock b:blocks.values()) for (String line:b.lines) {
                int at=line.indexOf(" = ");
                String key=at<0?"":line.substring(0,at);
                Matcher r=READ32.matcher(line),w=WRITE32.matcher(line);
                String access=r.matches()?r.group(2):w.matches()?w.group(2):null;
                Matcher refs=REGISTER.matcher(at<0?line:line.substring(at+3));
                while (refs.find()) {
                    String value=refs.group();
                    if (shapes.containsKey(value) && !value.equals(items.get(key))) eligible.remove(value);
                    if (items.containsKey(value) && !fields.containsKey(key) && !items.containsKey(key))
                        eligible.remove(items.get(value));
                    if (fields.containsKey(value) && !value.equals(access)) eligible.remove(fields.get(value).base);
                }
            }
        }
    }

    boolean fold(Map<String,BasicBlock> blocks) {
        if (shapes.isEmpty()) return false;
        View view=new View(blocks);
        if (view.eligible.isEmpty()) return false;
        record Store(BasicBlock block,int at,String row,String ptr,String value) {}
        record Read(BasicBlock block,String row,Member member) {}
        record Part(String op,String prev,String term) {}
        Map<Member,Store> stores=new LinkedHashMap<>();
        Set<Member> seen=new HashSet<>(),multiple=new HashSet<>();
        Map<String,Read> reads=new HashMap<>();
        Map<String,Integer> uses=new HashMap<>();
        for (BasicBlock b:blocks.values()) for (int i=0;i<b.lines.size();i++) {
            String line=b.lines.get(i);
            int at=line.indexOf(" = ");
            Matcher ref=REGISTER.matcher(at<0?line:line.substring(at+3));
            while (ref.find()) uses.merge(ref.group(),1,Integer::sum);
            Matcher w=WRITE32.matcher(line),r=READ32.matcher(line);
            boolean write=w.matches();
            if (!write && !r.matches()) continue;
            String ptr=write?w.group(2):r.group(2);
            Member field=view.fields.get(ptr);
            if (field==null || !view.eligible.contains(field.base)) continue;
            String row=view.origins.get(ptr);
            if (write) {
                if (stores.put(field,new Store(b,i,row,ptr,w.group(1)))!=null || w.group(1).equals("undef"))
                    multiple.add(field);
            } else {
                if (!seen.add(field)) multiple.add(field);
                reads.put(r.group(1),new Read(b,row,field));
            }
        }
        for (BasicBlock b:blocks.values()) {
            Map<String,Part> expressions=new LinkedHashMap<>();
            for (String s:b.lines) {
                int at=s.indexOf(" = ");
                if (at<0) continue;
                Matcher m=BINARY.matcher(s.substring(at+3));
                if (m.matches() && (m.group(1).equals("add") || m.group(1).equals("sub"))
                        && reads.containsKey(m.group(3)))
                    expressions.put(s.substring(0,at),new Part(m.group(1),m.group(2),m.group(3)));
            }
            if (expressions.size()<3) continue;
            for (int i=b.lines.size()-1;i>=0;i--) {
                String s=b.lines.get(i);
                int at=s.indexOf(" = ");
                if (at<0) continue;
                String root=s.substring(0,at),key=root;
                Part last=expressions.get(root);
                if (last==null) continue;
                List<String> terms=new ArrayList<>();
                while (key.equals(root) || uses.getOrDefault(key,0)==1) {
                    Part p=expressions.get(key);
                    if (p==null || !p.op.equals(last.op)) break;
                    terms.add(p.term);
                    key=p.prev;
                }
                if (terms.size()<3) continue;
                Map<String,Store> selected=new LinkedHashMap<>();
                Store dest=null;
                String readBase=reads.get(last.term).row;
                for (String term:terms) {
                    Read r=reads.get(term);
                    Store w=stores.get(r.member);
                    if (w==null || w.block==b || r.block!=b || !r.row.equals(readBase)
                            || uses.get(term)!=1 || multiple.contains(r.member)) continue;
                    if (dest!=null && (w.block!=dest.block || !dest.row.equals(w.row))) continue;
                    if (dest==null || w.at>dest.at) dest=w;
                    selected.put(term,w);
                }
                if (selected.size()<3) continue;
                List<String> out=new ArrayList<>();
                String sum=null,representative=null;
                for (var e:selected.entrySet()) {
                    Store w=e.getValue();
                    if (w==dest) representative=e.getKey();
                    sum=sum==null?w.value:ir.appendInstruction(out,"add i32 "+sum+", "+w.value);
                    w.block.lines.set(w.at,"");
                }
                out.add("store i32 "+sum+", ptr "+dest.ptr);
                dest.block.lines.addAll(dest.at,out);
                dest.block.lines.removeIf(String::isEmpty);
                out.clear();
                for (String term:terms) if (!selected.containsKey(term))
                    key=ir.appendInstruction(out,last.op+" i32 "+key+", "+term);
                out.add(root+" = "+last.op+" i32 "+key+", "+representative);
                b.lines.remove(i);
                b.lines.addAll(i,out);
                return true;
            }
        }
        return false;
    }

    void analyze(Map<String,BasicBlock> blocks,Map<String,Span> loads,Map<String,Span> indices) {
        if (shapes.isEmpty()) return;
        View view=new View(blocks);
        if (view.eligible.isEmpty()) return;
        Map<String,Span> facts=new LinkedHashMap<>(loads);
        facts.putAll(indices);
        for (BasicBlock b:blocks.values()) for (String s:b.lines) {
            int at=s.indexOf(" = ");
            if (at>=0) facts.putIfAbsent(s.substring(0,at),Span.infer(facts,s.substring(at+3)));
        }
        for (BasicBlock b:blocks.values()) for (String s:b.lines) {
            Matcher w=WRITE32.matcher(s);
            if (!w.matches()) continue;
            Member k=view.fields.get(w.group(2));
            if (k!=null && view.eligible.contains(k.base))
                ranges.merge(k,Span.get(facts,w.group(1)),Span::union);
        }
        for (BasicBlock b:blocks.values()) for (String s:b.lines) {
            Matcher r=READ32.matcher(s);
            if (!r.matches()) continue;
            Span value=ranges.get(view.fields.get(r.group(2)));
            if (value!=null && !value.equals(Span.FULL)) loads.put(r.group(1),value.union(new Span(0,0)));
        }
    }

    void shrink(Map<String,BasicBlock> blocks) {
        if (ranges.isEmpty()) return;
        View view=new View(blocks);
        record Layout(String element,String extend,String row) {}
        Map<String,Layout> layouts=new LinkedHashMap<>();
        for (String base:view.eligible) {
            Shape shape=shapes.get(base);
            if ((long)shape.rows*shape.columns<16384) continue;
            Span all=new Span(0,0);
            for (var f:view.fields.values()) if (f.base.equals(base))
                all=all.union(ranges.getOrDefault(f,Span.FULL));
            boolean signed=all.lo()<0;
            int bits=signed?(all.lo()>=-128 && all.hi()<128?8:
                    all.lo()>=-32768 && all.hi()<32768?16:32):all.hi()<256?8:all.hi()<65536?16:32;
            if (bits==32) continue;
            layouts.put(base,new Layout("i"+bits,signed?"sext":"zext","["+shape.columns+" x i"+bits+"]"));
        }
        if (layouts.isEmpty()) return;
        for (BasicBlock b:blocks.values()) {
            List<String> out=new ArrayList<>();
            for (String line:b.lines) {
                int at=line.indexOf(" = ");
                String key=at<0?"":line.substring(0,at);
                Member field=view.fields.get(key);
                String base=field!=null?field.base:view.items.getOrDefault(key,key);
                Layout l=layouts.get(base);
                if (l!=null) {
                    out.add(line.replace(shapes.get(base).type,l.row));
                    continue;
                }
                Matcher r=READ32.matcher(line),w=WRITE32.matcher(line);
                boolean read=r.matches();
                Member location=view.fields.get(read?r.group(2):w.matches()?w.group(2):"");
                Layout layout=location==null?null:layouts.get(location.base);
                if (layout==null) { out.add(line); continue; }
                String type=layout.element;
                if (read) {
                    String v=ir.appendInstruction(out,"load "+type+", ptr "+r.group(2)+", align 1");
                    out.add(key+" = "+layout.extend+" "+type+" "+v+" to i32");
                } else {
                    String v=ir.appendInstruction(out,"trunc i32 "+w.group(1)+" to "+type);
                    out.add("store "+type+" "+v+", ptr "+w.group(2)+", align 1");
                }
            }
            b.lines=out;
        }
    }
}

final class RecursionCache {
    private static final Pattern SIGNATURE=Pattern.compile("define i32 @(\\w+)\\((i32 %arg\\d+(?:, i32 %arg\\d+){0,2})\\) \\{");
    private static final int SIZE=8192;
    private int count;
    private final StringBuilder tables=new StringBuilder();
    final InterleavedCalls lanes=new InterleavedCalls();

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
                    if (IRGenerator.constant(value)==null && !bounded.contains(value)
                            && origin.getOrDefault(value,-1)!=i) return false;
                }
                most=Math.max(most,++calls);
            } else {

                Matcher op=IRGenerator.BINARY.matcher(rhs);
                if (!op.matches()) continue;
                Integer arg=origin.get(op.group(2)), k=IRGenerator.constant(op.group(3));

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
            String symbol=n==2 && m.group(2).equals("i32 %arg0, i32 %arg1")?"@"+m.group(1):null;
            String cached=cacheLoop(optimized,false,symbol);
            if (!cached.equals(optimized) || n!=2 || !optimized.contains(" = srem i32 ")) return cached;

            String before=String.join("\n",original);
            String paired=cacheLoop(before,true,symbol);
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
        String transformed=cacheLoop(original,false,symbol);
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

    private String cacheLoop(String original,boolean requirePair,String symbol) {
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
            lanes.note(symbol,credit,a,b,states.get(1-rem),states.get(rem),updates.get(1-rem),updates.get(rem),continuation);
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

final class RepeatCells {
    private final IRGenerator ir;
    private static final Pattern STORE=Pattern.compile("store i32 ([^,]+), ptr (%\\w+)");
    private static final Pattern LOAD=Pattern.compile("load i32, ptr (%\\w+)");
    RepeatCells(IRGenerator ir) { this.ir=ir; }
    private String op(List<String> dst,String rhs) { return ir.appendInstruction(dst,rhs); }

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
            } else if (!(IRGenerator.BINARY.matcher(rhs).matches() || rhs.startsWith("phi i32 ")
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
                Matcher label=IRGenerator.REGISTER.matcher(line);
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
                    if (!(rhs.startsWith("phi i32 ") || IRGenerator.BINARY.matcher(rhs).matches()
                            || rhs.startsWith("icmp ") || rhs.startsWith("select i1 ") || rhs.startsWith("zext ")
                            || rhs.startsWith("and ") || rhs.startsWith("or ") || rhs.startsWith("xor "))) return null;
                    cycle|=rhs.startsWith("phi i32 ");
                    inside.add(line.substring(0,at));
                    if (rhs.startsWith("phi i32 ")) live.add(line.substring(0,at));
                }
            }
            if (!cycle) return null;
            for (String line:middle) {
                Matcher m=IRGenerator.REGISTER.matcher(line);
                while (m.find()) if (!inside.contains(m.group()) && !m.group().matches("%arg[0-9]+")) return null;
            }
            List<String> suffix=lines.subList(end+1,lines.size());
            String output=null;
            for (String line:suffix) {
                Matcher m=IRGenerator.REGISTER.matcher(line);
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

    String reuse(String line,Map<String,IRGenerator.Span> bounds) {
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
            if (IRGenerator.constant(x)!=null || args.containsKey(x)) continue;
            int j=args.size();
            if (j>=2 || !x.startsWith("%")) return line;
            IRGenerator.Span span=IRGenerator.Span.get(bounds,x);
            lower[j]=span.lo();
            count[j]=span.hi()-span.lo()+1;
            if (count[j]<2 || count[j]>49152) return line;
            args.put(x,j==0?"%x":"%y");
            actual.add(arg);
        }
        if (args.isEmpty() || count[0]*count[1]>49152) return line;
        Site key=new Site(IRGenerator.renameValues(call,args),lower[0],count[0],lower[1],count[1]);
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
            for (String line:r.prefix) code.add(IRGenerator.renameValues(line,names));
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
        else for (String line:r.body) code.add(IRGenerator.renameValues(line,names));
        code.add("%wide = zext i32 "+result+" to i64");
        code.add("%tag = or i64 %wide, 4294967296");
        code.add("store i64 %tag, ptr %addr, align 8");
        if (r==null) code.add("ret i32 %result");
        else {
            code.add("br label %resume");
            code.add("resume:");
            code.add("%chosen = phi i32 [ %value, %known ], [ "+result+", %"+r.exit+" ]");
            names.put(r.output,"%chosen");
            for (String line:r.suffix) code.add(IRGenerator.renameValues(line,names));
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

final class SentinelScan {
    private static final Pattern NAME=Pattern.compile("@(\\w+)\\(");
    private static final Pattern ARRAY=Pattern.compile("(%\\w+) = getelementptr \\[(\\d+) x i32\\], ptr (\\S+), i32 0, i32 (\\S+)");
    private static final Pattern OBJECT=Pattern.compile("([@%]\\S+) = (?:global|alloca) \\[(\\d+) x i32\\](?: zeroinitializer)?");
    private static final Pattern CALL=Pattern.compile("%\\w+ = call \\S+ @(\\w+)\\((.*)\\)");
    private final IRGenerator ir;
    private final Set<String> primitives;
    private final Map<String,Integer> storage=new HashMap<>();
    private final Map<String,Map<String,Integer>> capacities=new HashMap<>();
    private String current;

    private static String name(String header) {
        Matcher m=NAME.matcher(header);
        return m.find()?m.group(1):"";
    }

    SentinelScan(IRGenerator generator,Set<String> declarations,String[] module) {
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

    private BasicBlock block() { return new BasicBlock("p6find"+ir.optimizedName().substring(1)); }
    private String op(BasicBlock b,String rhs) { return ir.appendInstruction(b.lines,rhs); }
    private static String edge(String value,BasicBlock from) { return "[ "+value+", %"+from.name+" ]"; }
    private static void branch(BasicBlock b,String flag,BasicBlock yes,BasicBlock no) {
        b.lines.add("br i1 "+flag+", label %"+yes.name+", label %"+no.name);
    }

    private record Test(String key,String pred,String bound,boolean left) {}
    private static Test test(String line,String key,String value,String index) {
        if (!line.startsWith(key+" = ")) return null;
        Matcher cmp=COMPARE.matcher(line.substring(key.length()+3));
        if (!cmp.matches()) return null;
        boolean left=value.equals(cmp.group(2));
        if (!left && !value.equals(cmp.group(3))) return null;
        String limit=cmp.group(left?3:2);
        if (limit.equals(value) || limit.equals(index) || limit.equals("undef")) return null;
        return new Test(key,cmp.group(1),limit,left);
    }

    boolean pair(Map<String,BasicBlock> blocks,BasicBlock h,CompactStorage compact,Map<String,Span> bounds) {
        if (h.predecessors.size()!=2 || h.lines.size()!=5 || !h.lines.get(0).contains(" = phi i32 ")) return false;
        String phi=h.lines.get(0), index=phi.split(" = ")[0];
        Matcher addr=ARRAY.matcher(h.lines.get(1)), load=READ32.matcher(h.lines.get(2)), br=COND.matcher(terminator(h));
        if (!addr.matches() || !load.matches() || !br.matches()
                || !index.equals(addr.group(4)) || !addr.group(1).equals(load.group(2))) return false;
        Test first=test(h.lines.get(3),br.group(1),load.group(1),index);
        if (first==null) return false;
        for (int which=2;which<=3;which++) {
            BasicBlock mid=blocks.get(br.group(which)), direct=blocks.get(br.group(5-which));
            Matcher second=COND.matcher(terminator(mid));
            if (mid==h || mid.predecessors.size()!=1 || mid.lines.size()!=2 || !second.matches()) continue;
            Test other=test(mid.lines.get(0),second.group(1),load.group(1),index);
            if (other==null) continue;
            BasicBlock yes=blocks.get(second.group(2)), no=blocks.get(second.group(3));
            boolean yesRuns=h.predecessors.contains(yes);
            BasicBlock body=yesRuns?yes:no,exit=yesRuns?no:yes;
            if (body==exit || body==h || body==mid || exit==mid || exit==h || !h.predecessors.contains(body)
                    || !terminator(body).equals("br label %"+h.name) || (direct!=body && direct!=exit)
                    || body.lines.get(0).contains(" = phi ") || exit.lines.get(0).contains(" = phi ")) continue;
            if (body.predecessors.size()!=(direct==body?2:1) || !body.predecessors.contains(mid)
                    || (direct==body && !body.predecessors.contains(h))) continue;
            String update=edgeValue(phi,body.name);
            if (update==null) continue;
            return pairScan(blocks,h,body,addr,index,update,first,other,which==2,
                            direct==body,yesRuns,compact,bounds);
        }
        return false;
    }

    boolean singleBackedge(Map<String,BasicBlock> blocks,BasicBlock h,CompactStorage compact,Map<String,Span> bounds) {
        if (h.predecessors.size()!=2 || (h.lines.size()!=4 && h.lines.size()!=5)
                || !h.lines.get(0).contains(" = phi i32 ")) return false;
        String phi=h.lines.get(0), index=phi.split(" = ")[0];
        Matcher addr=ARRAY.matcher(h.lines.get(1)), load=READ32.matcher(h.lines.get(2));
        if (!addr.matches() || !load.matches() || !index.equals(addr.group(4))
                || !addr.group(1).equals(load.group(2))) return false;
        BasicBlock condition=h;
        if (h.lines.size()==4) {
            String edge=terminator(h);
            if (!edge.startsWith("br label %")) return false;
            condition=blocks.get(edge.substring(10));
            if (condition==null || condition==h || condition.lines.size()!=2
                    || condition.predecessors.size()!=1) return false;
        }
        Matcher br=COND.matcher(terminator(condition));
        if (!br.matches()) return false;
        Test t=test(condition.lines.get(condition.lines.size()-2),br.group(1),load.group(1),index);
        if (t==null) return false;
        for (int which=2;which<=3;which++) {
            BasicBlock first=blocks.get(br.group(which)), body=first, exit=blocks.get(br.group(5-which));
            if (first==exit || first==condition || first==h || exit==h || exit==condition
                    || first.predecessors.size()!=1) continue;
            if (first.lines.size()==1 && terminator(first).startsWith("br label %"))
                body=blocks.get(terminator(first).substring(10));
            if (body==null || body==exit || body==condition || body==h || body.predecessors.size()!=1
                    || !h.predecessors.contains(body) || !terminator(body).equals("br label %"+h.name)) continue;
            String update=edgeValue(phi,body.name);
            if (update!=null && pairScan(blocks,h,body,addr,index,update,t,null,which==2,
                    false,true,compact,bounds)) return true;
        }
        return false;
    }

    private String comparePack(BasicBlock b,Test test,String value,int width,CompactStorage.Element narrow,
                               Span range) {
        String type=narrow==null?"i32":narrow.type();
        String vec="<"+width+" x "+type+">", indices="<"+width+" x i32>";
        String key=test.bound, cmp=test.pred;
        if (narrow!=null) {
            key=op(b,"trunc i32 "+key+" to "+type);
            if (!narrow.signed() && cmp.startsWith("s")) cmp="u"+cmp.substring(1);
        }
        String k=op(b,"insertelement "+vec+" poison, "+type+" "+key+", i32 0");
        k=op(b,"shufflevector "+vec+" "+k+", "+vec+" poison, "+indices+" zeroinitializer");
        String result=op(b,"icmp "+cmp+" "+vec+" "+(test.left?value:k)+", "+(test.left?k:value));
        result=op(b,"bitcast <"+width+" x i1> "+result+" to i"+width);
        if (narrow==null) return result;

        int count=type.equals("i8")?256:65536, lo=narrow.signed()?-(count/2):0, hi=lo+count-1;
        if (range.lo()>=lo && range.hi()<=hi) return result;
        String mask="i"+width+" ";
        if (test.pred.equals("eq") || test.pred.equals("ne")) {
            String pos=lo==0?test.bound:op(b,"sub i32 "+test.bound+", "+lo);
            String fits=op(b,"icmp ult i32 "+pos+", "+count);
            return op(b,"select i1 "+fits+", "+mask+result+", "+mask+(test.pred.equals("ne")?-1:0));
        }
        boolean high=test.pred.startsWith("sl")==test.left;
        if (range.lo()<lo) {
            String smaller=op(b,"icmp slt i32 "+test.bound+", "+lo);
            result=op(b,"select i1 "+smaller+", "+mask+(high?0:-1)+", "+mask+result);
        }
        if (range.hi()>hi) {
            String bigger=op(b,"icmp sgt i32 "+test.bound+", "+hi);
            result=op(b,"select i1 "+bigger+", "+mask+(high?-1:0)+", "+mask+result);
        }
        return result;
    }

    private boolean pairScan(Map<String,BasicBlock> blocks,BasicBlock h,BasicBlock body,Matcher addr,
                             String index,String update,Test a,Test b,boolean then,boolean quick,
                             boolean positive,CompactStorage compact,Map<String,Span> bounds) {
        String base=addr.group(3);
        int length=capacity(base);
        if (length<32 || (body.lines.size()!=2 && body.lines.size()!=4)) return false;
        String increment=body.lines.get(0);
        int at=increment.indexOf(" = ");
        if (at<0) return false;
        String result=increment.substring(0,at);
        Matcher m=BINARY.matcher(increment.substring(at+3));
        if (!m.matches() || !m.group(2).equals(index) || !m.group(3).equals("1")) return false;
        String step=m.group(1);
        if (!step.equals("add") && !step.equals("sub")) return false;
        boolean rev=step.equals("sub"), ring=body.lines.size()==4;
        if (ring) {
            String cmp=body.lines.get(1);
            int n=cmp.indexOf(" = ");
            if (n<0 || !cmp.substring(n+3).equals("icmp eq i32 "+result+", "+(rev?-1:length))
                    || !body.lines.get(2).equals(update+" = select i1 "+cmp.substring(0,n)
                        +", i32 "+(rev?length-1:0)+", i32 "+result)) return false;
        } else if (!result.equals(update)) return false;
        BasicBlock before=h.predecessors.get(h.predecessors.get(0)==body?1:0);
        if (before==h || !terminator(before).equals("br label %"+h.name)) return false;
        String seed=edgeValue(h.lines.get(0),before.name);
        if (seed==null || seed.equals("undef")) return false;
        CompactStorage.Element narrow=compact.comparison(base,new Span(0,0));
        int w=narrow==null?8:narrow.type().equals("i8")?32:16;
        String vec="<"+w+" x i32>", intType="i"+w;
        BasicBlock check=block(), batch=block(), found=block();
        String next=ir.optimizedName();

        int boundary=rev?-1:length;
        String live=op(check,"phi i32 "+edge(result,body)+", "+edge(next,batch));
        if (ring) {
            String wrapped=op(check,"icmp eq i32 "+live+", "+boundary);
            live=op(check,"select i1 "+wrapped+", i32 "+(rev?length-1:0)+", i32 "+live);
        }
        String first=rev?op(check,"sub i32 "+live+", "+(w-1)):live;
        String fits=op(check,"icmp ule i32 "+first+", "+(length-w));
        branch(check,fits,batch,h);
        String ptr=op(batch,"getelementptr ["+addr.group(2)+" x i32], ptr "+base+", i32 0, i32 "+first);
        String v=op(batch,"load "+vec+", ptr "+ptr+", align 4");
        String lanes=vec;
        if (narrow!=null) {
            lanes="<"+w+" x "+narrow.type()+">";
            v=op(batch,"trunc "+vec+" "+v+" to "+lanes);
        }
        v=op(batch,"freeze "+lanes+" "+v);

        boolean hit=b==null && (then?a.pred.equals("ne"):a.pred.equals("eq"));
        Test comparison=hit?new Test(a.key,"eq",a.bound,a.left):a;
        String p=comparePack(batch,comparison,v,w,narrow,Span.get(bounds,a.bound));
        String bits=!hit && then==quick?op(batch,"xor "+intType+" "+p+", -1"):p;
        if (b!=null) {
            String q=comparePack(batch,b,v,w,narrow,Span.get(bounds,b.bound));

            q=op(batch,"freeze "+intType+" "+q);
            if (!positive) q=op(batch,"xor "+intType+" "+q+", -1");
            bits=op(batch,(quick?"or ":"and ")+intType+" "+bits+", "+q);
        }
        String all=op(batch,"icmp eq "+intType+" "+bits+", "+(hit?0:-1));
        batch.lines.add(next+" = "+step+" i32 "+live+", "+w);
        branch(batch,all,check,found);
        String f="@llvm."+(rev?"ctlz":"cttz")+"."+intType;
        primitives.add("declare "+intType+" "+f+"("+intType+", i1 immarg)\n");
        String misses=hit?bits:op(found,"xor "+intType+" "+bits+", -1");
        String n=op(found,"call "+intType+" "+f+"("+intType+" "+misses+", i1 true)");
        if (w<32) n=op(found,"zext "+intType+" "+n+" to i32");
        String pos=op(found,step+" i32 "+live+", "+n);
        found.lines.add("br label %"+h.name);
        int warmup=b==null?5:quick?12:2;
        String target=ir.optimizedName();
        before.lines.add(before.lines.size()-1,target+" = "+step+" i32 "+seed+", "+warmup);
        h.lines.set(0,index+" = phi i32 "+edge(seed,before)+", "+edge(result,body)
                +", "+edge(live,check)+", "+edge(pos,found));
        body.lines.remove(body.lines.size()-1);
        if (ring) {

            int atEnd=before.lines.size()-1;
            String past=ir.optimizedName(),initial=ir.optimizedName();
            before.lines.add(atEnd,past+" = icmp "+(rev?"slt":"ugt")+" i32 "+target+", "+boundary);
            before.lines.add(atEnd+1,initial+" = select i1 "+past+", i32 "+boundary+", i32 "+target);
            target=ir.optimizedName();
            h.lines.add(1,target+" = phi i32 "+edge(initial,before)+", "+edge(target,body)
                    +", "+edge(""+boundary,check)+", "+edge(""+boundary,found));
            body.lines.subList(1,3).clear();
        }
        String ready=op(body,"icmp eq i32 "+result+", "+target);
        branch(body,ready,check,h);
        for (BasicBlock block:List.of(check,batch,found)) blocks.put(block.name,block);
        return true;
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

        String next=ir.optimizedName();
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
                    String local=ir.appendInstruction(code,gep+index);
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

final class ShiftBatch {
    private final IRGenerator ir;
    ShiftBatch(IRGenerator ir) { this.ir=ir; }
    private String op(BasicBlock b,String expression) { return ir.appendInstruction(b.lines,expression); }
    private BasicBlock block() { return new BasicBlock("p6shift"+ir.optimizedName().substring(1)); }

    void apply(Map<String,BasicBlock> blocks,BasicBlock begin,BasicBlock tail,
               String pred,String change,String array,String compare,
               String index,String next,String load,String start) {
        Matcher step=BINARY.matcher(change),addr=ARRAY_GEP.matcher(array);
        Matcher check=COMPARE.matcher(compare);
        if (!step.matches() || !addr.matches() || !check.matches()) return;
        boolean back=step.group(1).equals("sub");
        String k=step.group(3), type=addr.group(1), root=addr.group(2);
        Integer n=constant(type.substring(1,type.indexOf(' ')));
        if (n==null || n<32 || k.equals(index) || k.equals("undef") || k.equals("poison")
                || !blocks.get("entry").lines.contains(root+" = alloca "+type)) return;

        if (k.startsWith("%") && blocks.values().stream().anyMatch(b->
                b.lines.stream().anyMatch(t->t.startsWith(k+" = phi ")))) return;
        if (back) {
            if (!pred.equals("icmp sge i32 "+index+", "+k) && !pred.equals("icmp sge i32 "+next+", 0")) return;
        } else if (!pred.equals("icmp slt i32 "+next+", "+n)) {
            String prefix="icmp slt i32 "+index+", ";
            if (!pred.startsWith(prefix)) return;
            String upper=pred.substring(prefix.length());
            Integer gap=constant(k);
            if (gap!=null) {
                if (!Integer.valueOf(n-gap).equals(constant(upper))) return;
            } else {
                String difference=upper+" = sub i32 "+n+", "+k;
                if (blocks.values().stream().noneMatch(b->b.lines.contains(difference))) return;
            }
        }
        boolean left=check.group(2).equals(load);
        if (!left && !check.group(3).equals(load)) return;
        String threshold=check.group(left?3:2);
        if (threshold.equals(index) || threshold.equals(next) || threshold.equals(load)
                || threshold.equals("undef") || threshold.equals("poison")) return;
        String gep="getelementptr "+type+", ptr "+root+", i32 0, i32 ";
        generate(blocks,begin,tail,start,gep,n,k,back,check.group(1),threshold,left);
    }

    private void generate(Map<String,BasicBlock> blocks,BasicBlock begin,BasicBlock tail,String start,
                          String gep,int n,String k,boolean back,String cmp,String threshold,boolean left) {
        int width=16;
        Integer step=constant(k);
        if (n<=width || step!=null && step!=1) return;
        BasicBlock check=block(),read=block(),write=block();
        String finish=ir.optimizedName();
        String pos=op(check,"phi i32 [ "+start+", %"+begin.name+" ], [ "+finish+", %"+write.name+" ]");
        begin.lines.remove(begin.lines.size()-1);

        String access=back?op(check,"sub i32 "+pos+", "+width):pos;
        String fits=op(check,"icmp ult i32 "+access+", "+(n-width));
        if (step==null) {
            String one=op(begin,"icmp eq i32 "+k+", 1");
            begin.lines.add("br i1 "+one+", label %"+check.name+", label %"+tail.name);
        } else begin.lines.add("br label %"+check.name);
        check.lines.add("br i1 "+fits+", label %"+read.name+", label %"+tail.name);
        String vec="<"+width+" x i32>";
        String broadcast=op(read,"insertelement "+vec+" poison, i32 "+threshold+", i32 0");
        broadcast=op(read,"shufflevector "+vec+" "+broadcast+", "+vec+" poison, "+vec+" zeroinitializer");
        read.lines.add(finish+" = "+(back?"sub":"add")+" i32 "+pos+", "+width);
        String x=back?access:op(read,"add i32 "+pos+", 1");
        String at=op(read,gep+x),group=op(read,"load "+vec+", ptr "+at+", align 4");
        group=op(read,"freeze "+vec+" "+group);
        String pred=op(read,"icmp "+cmp+" "+vec+" "+(left?group:broadcast)+", "+(left?broadcast:group));
        String mask=op(read,"bitcast <"+width+" x i1> "+pred+" to i"+width);
        String ok=op(read,"icmp eq i"+width+" "+mask+", -1");
        String y=back?op(write,"add i32 "+access+", 1"):pos;
        String to=op(write,gep+y);
        write.lines.add("store "+vec+" "+group+", ptr "+to+", align 4");
        read.lines.add("br i1 "+ok+", label %"+write.name+", label %"+tail.name);
        write.lines.add("br label %"+check.name);
        String seed="[ "+pos+", %"+check.name+" ], [ "+pos+", %"+read.name+" ]";
        if (step==null) seed+=", [ "+start+", %"+begin.name+" ]";
        tail.lines.set(0,tail.lines.get(0).replace("[ "+start+", %"+begin.name+" ]",seed));
        for (BasicBlock b:List.of(check,read,write)) blocks.put(b.name,b);
    }
}

final class SignedCycle {
    private final String key,numerator;
    private final int modulus;
    private final IRGenerator ir;
    private String stride,absoluteSum;

    private SignedCycle(IRGenerator ir,String key,String numerator,int modulus) {
        this.key=key; this.numerator=numerator; this.modulus=modulus; this.ir=ir;
    }

    static SignedCycle match(IRGenerator ir,Loop l,String key) {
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

    private String op(BasicBlock b,String rhs) { return ir.appendInstruction(b.lines,rhs); }
    private String magnitude(BasicBlock b,String x) {
        String mask=op(b,"ashr i32 "+x+", 31");
        String flipped=op(b,"xor i32 "+x+", "+mask);
        return op(b,"sub i32 "+flipped+", "+mask);
    }
    private String accumulate(BasicBlock start,BasicBlock header,BasicBlock b,String type,String action,String x) {
        String prev=ir.optimizedName(),next=ir.optimizedName();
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

final class SmallLoops {
    private final IRGenerator ir;
    private int budget=260;
    SmallLoops(IRGenerator ir) { this.ir=ir; }

    private record Pair(String value,String position) {}

    private Pair choose(List<String> code,List<Pair> items,int lo,int hi,String predicate) {
        if (hi-lo==1) return items.get(lo);
        int mid=(lo+hi)/2;
        Pair a=choose(code,items,lo,mid,predicate), b=choose(code,items,mid,hi,predicate);
        String test=ir.appendInstruction(code,"icmp "+predicate+" i32 "+b.value+", "+a.value);
        String select="select i1 "+test+", i32 ";
        return new Pair(ir.appendInstruction(code,select+b.value+", i32 "+a.value),
                        ir.appendInstruction(code,select+b.position+", i32 "+a.position));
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
        Winner w=n>=2?ir.indexedExtremum(l,step<0):null;

        if (w!=null && n<4 && (Math.abs(step)!=1 || !ir.firstWins(l,w))) w=null;
        if (w==null && n>12) return false;
        int divisions=0;
        for (String line:l.instructions())
            if (line.contains(" = phi ") || line.contains(" = alloca ") || line.contains("undef")
                    || line.contains("poison") || line.endsWith(":")) return false;
            else if (line.contains(" = srem ") || line.contains(" = sdiv ")) divisions++;

        if (divisions>=2 && n>=2) return false;
        if (divisions==1 && n>=4 && ir.shortReduction(blocks,l,n,step,exit,loads,bounds)) {
            budget-=cost;
            return true;
        }

        Map<String,String> state=new LinkedHashMap<>(l.initial());
        List<String> code=new ArrayList<>();
        List<Pair> items=new ArrayList<>();
        boolean displaced=w!=null && ir.firstWins(l,w);
        if (w!=null && !displaced) items.add(new Pair(state.get(w.value()),state.get(w.position())));
        for (int i=0;i<n;i++) {
            Map<String,String> names=new HashMap<>(state);
            names.put(l.condition(),"true");
            for (String line:l.instructions()) {
                int eq=line.indexOf(" = ");
                if (eq<0) code.add(renameValues(line,names));
                else {
                    String rhs=renameValues(line.substring(eq+3),names);
                    String old=line.substring(0,eq),fresh=ir.appendInstruction(code,rhs);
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
            ir.forwardWinner(l,w,blocks.get(exit),displaced);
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

final class SparseResult {
    private static final Pattern STORE=Pattern.compile("store i32 ([^,]+), ptr (%\\w+)");
    private static final Pattern LOAD=Pattern.compile("load i32, ptr (%\\w+)");
    private final IRGenerator ir;
    SparseResult(IRGenerator ir) { this.ir=ir; }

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

                String delta=ir.appendInstruction(result,"sub i32 "+index+", "+low);
                String in=ir.appendInstruction(result,"icmp ult i32 "+delta+", "+trips);
                String safe=ir.appendInstruction(result,"select i1 "+in+", i32 "+index+", i32 "+low);
                Map<String,String> names=new HashMap<>();
                names.put(loop.index(),safe);
                names.put(loop.condition(),"true");
                for (String op:loop.instructions()) {
                    int cut=op.indexOf(" = ");
                    if (cut<0) result.add(renameValues(op,names));
                    else {
                        String value=ir.appendInstruction(result,renameValues(op.substring(cut+3),names));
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

final class StableRead {
    private static final Pattern STEP=Pattern.compile("(%\\w+) = (.+)");
    private final IRGenerator ir;
    private final Map<String,BasicBlock> graph;
    private boolean ready=true;

    StableRead(IRGenerator ir,Map<String,BasicBlock> graph) {
        this.ir=ir;
        this.graph=graph;
        for (BasicBlock b:graph.values()) for (String line:b.lines)
            if (line.contains("call ") && !line.contains(" @read(") && !line.contains(" @write(")
                    && !line.contains(" @llvm.")) ready=false;
    }
    private static BasicBlock single(BasicBlock b) {
        return b.predecessors.size()==1?b.predecessors.get(0):null;
    }
    private static BasicBlock other(BasicBlock b,BasicBlock p) {
        if (b.predecessors.size()!=2 || !b.predecessors.contains(p)) return null;
        return b.predecessors.get(0)==p?b.predecessors.get(1):b.predecessors.get(0);
    }
    private static boolean usesOnly(String expr,Set<String> known) {
        Matcher m=REGISTER.matcher(expr);
        while (m.find()) if (!known.contains(m.group())) return false;
        return true;
    }
    private static String compared(String line,String cond,String op,String value) {
        if (!line.startsWith(cond+" = ")) return null;
        Matcher cmp=COMPARE.matcher(line.substring(cond.length()+3));
        if (!cmp.matches() || !cmp.group(1).equals(op)) return null;
        if (value.equals(cmp.group(2))) return cmp.group(3);
        if (value.equals(cmp.group(3))) return cmp.group(2);
        return null;
    }
    private static boolean local(BasicBlock entry,Matcher gep) {
        return entry.lines.contains(gep.group(2)+" = alloca "+gep.group(1));
    }
    private String op(BasicBlock b,String rhs) { return ir.appendInstruction(b.lines,rhs); }

    boolean run(BasicBlock head) {
        if (!ready || head.predecessors.size()!=2 || head.lines.size()!=5 ||
                !head.lines.get(0).contains(" = phi i32 ")) return false;
        Matcher first=COND.matcher(terminator(head));
        if (!first.matches()) return false;
        BasicBlock test=graph.get(first.group(2)),exit=graph.get(first.group(3));
        if (test.lines.size()!=2 || single(test)!=head || other(exit,head)!=test) return false;
        Matcher second=COND.matcher(terminator(test));
        if (!second.matches() || !second.group(3).equals(exit.name)) return false;
        BasicBlock body=graph.get(second.group(2)),start=other(head,body);
        if (start==null || single(body)!=test || !terminator(body).equals("br label %"+head.name) ||
                !terminator(start).equals("br label %"+head.name)) return false;
        BasicBlock top=single(start);
        if (top==null || !terminator(exit).equals("br label %"+top.name)) return false;
        BasicBlock init=other(top,exit),entry=graph.get("entry");
        Matcher outer=COND.matcher(terminator(top));
        if (init==null || !terminator(init).equals("br label %"+top.name)
                || !outer.matches() || !outer.group(2).equals(start.name) || outer.group(3).equals(start.name)) return false;
        List<BasicBlock> region=List.of(init,top,start,head,test,body,exit);
        if (new HashSet<>(region).size()!=region.size()) return false;
        String phi=head.lines.get(0),cursor=phi.split(" = ")[0];
        String initial=edgeValue(phi,start.name),next=edgeValue(phi,body.name);
        Matcher address=STEP.matcher(head.lines.get(1)),load=READ32.matcher(head.lines.get(2));
        if (initial==null || next==null || !address.matches() || !load.matches()
                || !address.group(1).equals(load.group(2))) return false;
        Matcher gep=ARRAY_GEP.matcher(address.group(2));
        if (!gep.matches() || !gep.group(3).equals(cursor) || !local(entry,gep)) return false;
        String array=gep.group(2),ptr=address.group(1),value=load.group(1);
        String empty=compared(head.lines.get(3),first.group(1),"ne",value);
        String key=compared(test.lines.get(0),second.group(1),"ne",value);
        if (empty==null || constant(empty)==null || key==null || !key.startsWith("%")) return false;

        int split=-1,capacity=0;
        Set<String> defined=new LinkedHashSet<>(Set.of(key)),moved=new HashSet<>();
        Map<String,String> owner=new HashMap<>();
        for (BasicBlock b:region) if (b!=init) for (String s:b.lines) {
            if (s.contains("call ") || s.contains("undef") || s.contains("poison") ||
                    s.contains("alloca ") || s.contains("volatile ")) return false;
            Matcher def=STEP.matcher(s);
            if (def.matches()) {
                Matcher a=ARRAY_GEP.matcher(def.group(2));
                if (a.matches() && local(entry,a)) owner.put(def.group(1),a.group(2));
            }
            if (!s.startsWith("store ")) continue;
            Matcher store=WRITE32.matcher(s);
            if (!store.matches() || !owner.containsKey(store.group(2))) return false;
            if (array.equals(owner.get(store.group(2))) && (b!=exit || !ptr.equals(store.group(2)))) return false;
        }
        for (int j=0;j<start.lines.size()-1;j++) {
            Matcher m=STEP.matcher(start.lines.get(j));
            if (!m.matches()) return false;
            if (key.equals(m.group(1))) {
                Matcher rem=BINARY.matcher(m.group(2));
                if (!rem.matches() || !rem.group(1).equals("srem")) return false;
                Integer bound=constant(rem.group(3));
                if (bound==null || bound<2 || bound>65536) return false;
                capacity=bound;
                split=j+1;
            } else if (split>=0) {
                if (!BINARY.matcher(m.group(2)).matches() || !usesOnly(m.group(2),defined)) return false;
                moved.add(m.group(1));
                defined.add(m.group(1));
            }
        }
        if (split<0 || !defined.contains(initial)) return false;
        defined=new HashSet<>(Set.of(key,cursor));
        for (String line:body.lines.subList(0,body.lines.size()-1)) {
            Matcher m=STEP.matcher(line);
            if (!m.matches() || !usesOnly(m.group(2),defined)) return false;
            String rhs=m.group(2);
            if (!BINARY.matcher(rhs).matches() && !COMPARE.matcher(rhs).matches() && !CHOICE.matcher(rhs).matches()) return false;
            defined.add(m.group(1));
        }
        if (!defined.contains(next)) return false;

        Map<String,String> alias=new LinkedHashMap<>();
        Set<String> fills=new HashSet<>(),flags=new HashSet<>();
        List<String> retained=new ArrayList<>();
        boolean stored=false;
        for (String line:exit.lines) {
            if (line.contains(" = phi ")) return false;
            Matcher read=READ32.matcher(line);
            if (!stored && read.matches() && read.group(2).equals(ptr)) {
                alias.put(read.group(1),value);
                continue;
            }
            if (!stored && read.matches() && (owner.get(read.group(2))==null
                    || array.equals(owner.get(read.group(2))))) return false;
            if (!stored && line.contains(" = load ") && !read.matches()) return false;
            String s=renameValues(line,alias);
            Matcher m=STEP.matcher(s);
            if (!stored && m.matches()) {
                if (empty.equals(compared(s,m.group(1),"eq",value))) flags.add(m.group(1));
                Matcher sel=CHOICE.matcher(m.group(2));
                if (sel.matches() && flags.contains(sel.group(1)) && key.equals(sel.group(2))
                        && value.equals(sel.group(3))) fills.add(m.group(1));
            }
            Matcher w=WRITE32.matcher(s);
            if (w.matches() && ptr.equals(w.group(2))) {
                if (stored || !fills.contains(w.group(1))) return false;
                stored=true;
                continue;
            }
            if (REGISTER.matcher(s).results().anyMatch(u->u.group().equals(ptr))) return false;
            retained.add(s);
        }
        if (!stored) return false;
        Set<String> confined=new HashSet<>(moved);
        confined.add(ptr);
        confined.add(first.group(1));
        confined.add(second.group(1));
        confined.addAll(alias.keySet());
        for (BasicBlock b:graph.values()) if (b!=exit && b!=start && b!=head && b!=test)
            for (String line:b.lines) if (REGISTER.matcher(line).results().anyMatch(u->confined.contains(u.group()))) return false;
        for (String line:retained) if (REGISTER.matcher(line).results().anyMatch(u->confined.contains(u.group()))) return false;

        ready=false;
        String id=ir.optimizedName().substring(6);
        BasicBlock clear=new BasicBlock("p6reset"+id),cold=new BasicBlock("p6cold"+id);
        BasicBlock hit=new BasicBlock("p6cached"+id),save=new BasicBlock("p6remember"+id);
        int size=(capacity*2+15)/16*16;
        String table=ir.optimizedName(),type="["+size+" x i32]";
        entry.lines.add(0,table+" = alloca "+type+", align 16");
        String inc=ir.optimizedName();
        String pos=op(clear,"phi i32 [ 0, %"+init.name+" ], [ "+inc+", %"+clear.name+" ]");
        String cell=op(clear,"getelementptr "+type+", ptr "+table+", i32 0, i32 "+pos);
        clear.lines.add("store <16 x i32> zeroinitializer, ptr "+cell+", align 16");
        clear.lines.add(inc+" = add i32 "+pos+", 16");
        String more=op(clear,"icmp slt i32 "+inc+", "+size);
        clear.lines.add("br i1 "+more+", label %"+clear.name+", label %"+top.name);
        init.lines.set(init.lines.size()-1,"br label %"+clear.name);
        top.lines.replaceAll(s->s.contains(" = phi ")?s.replace(", %"+init.name+" ]",", %"+clear.name+" ]"):s);

        cold.lines.addAll(start.lines.subList(split,start.lines.size()));
        start.lines=new ArrayList<>(start.lines.subList(0,split));

        String ok=op(start,"icmp ne i32 "+key+", "+empty);
        String slot=op(start,"add i32 "+key+", "+(capacity-1));
        String index=op(start,"getelementptr "+type+", ptr "+table+", i32 0, i32 "+slot);
        String code=op(start,"load i32, ptr "+index);
        String known=op(start,"icmp ne i32 "+code+", 0");
        String use=op(start,"and i1 "+ok+", "+known);
        start.lines.add("br i1 "+use+", label %"+hit.name+", label %"+cold.name);
        String found=op(hit,"sub i32 "+code+", 1");
        hit.lines.add("br label %"+exit.name);

        String k=ir.optimizedName(),v=ir.optimizedName();
        Map<String,String> sub=Map.of(cursor,k,value,v,"%"+exit.name,"%"+save.name,"%"+start.name,"%"+cold.name);
        for (BasicBlock b:List.of(head,test,body)) b.lines.replaceAll(s->renameValues(s,sub));

        save.lines.add("store i32 "+key+", ptr "+ptr);
        String encoded=op(save,"add i32 "+k+", 1");
        String fresh=op(save,"select i1 "+ok+", i32 "+encoded+", i32 0");
        save.lines.add("store i32 "+fresh+", ptr "+index);
        save.lines.add("br label %"+exit.name);
        exit.lines=new ArrayList<>();
        exit.lines.add(cursor+" = phi i32 [ "+found+", %"+hit.name+" ], [ "+k+", %"+save.name+" ]");
        exit.lines.add(value+" = phi i32 [ "+key+", %"+hit.name+" ], [ "+v+", %"+save.name+" ]");
        exit.lines.addAll(retained);
        for (BasicBlock b:List.of(clear,cold,hit,save)) graph.put(b.name,b);
        return true;
    }
}

final class StatePrefix {
    private static final Pattern SELECT=Pattern.compile("select i1 (%\\w+), i32 (\\S+), i32 (\\S+)");
    private static final int MASK=(1<<26)-1;
    record Plan(int count,String varying,int min,int max) {}

    private record Domain(long a,long b,long gap) {}
    private record Form(long x,long y,long lo,long hi) {
        Form plus(Form v) { return new Form(x+v.x,y+v.y,lo+v.lo,hi+v.hi); }
        Form minus(Form v) { return new Form(x-v.x,y-v.y,lo-v.hi,hi-v.lo); }
        long minimum(Domain d) {
            long p=x*d.a+y*(d.a+d.gap), q=x*d.a+y*d.b, r=x*(d.b-d.gap)+y*d.b;
            return -Math.floorDiv(-Math.min(p,Math.min(q,r))-lo,2);
        }
        long maximum(Domain d) {
            long p=x*d.a+y*(d.a+d.gap), q=x*d.a+y*d.b, r=x*(d.b-d.gap)+y*d.b;
            return Math.floorDiv(Math.max(p,Math.max(q,r))+hi,2);
        }
        Form half(Domain d) {
            if ((x&1)!=0 || (y&1)!=0) return null;
            return new Form(x/2,y/2,Math.floorDiv(lo,2)-(maximum(d)>0?1:0),
                    -Math.floorDiv(-hi,2)+(minimum(d)<0?1:0));
        }
    }

    private static Form value(Map<String,Form> defs,String operand) {
        Integer k=constant(operand);
        return k==null?defs.get(operand):new Form(0,0,2L*k,2L*k);
    }

    private static long transfer(Loop l,Domain domain,String x,String y,boolean choice) {
        Map<String,Form> defs=new HashMap<>();
        defs.put(x,new Form(2,0,0,0));
        defs.put(y,new Form(0,2,0,0));
        String flag=null;
        for (String line:l.instructions()) {
            int at=line.indexOf(" = ");
            if (at<0) continue;
            String rhs=line.substring(at+3),name=line.substring(0,at);
            Matcher sel=SELECT.matcher(rhs),op=BINARY.matcher(rhs);
            Form form=null;
            if (sel.matches()) {
                if (flag==null) flag=sel.group(1);
                if (!flag.equals(sel.group(1))) return -1;
                form=value(defs,sel.group(choice?2:3));
            } else if (op.matches()) {
                Form u=value(defs,op.group(2)), v=value(defs,op.group(3));
                if (u==null || v==null) continue;
                form=switch(op.group(1)) {
                    case "add" -> u.plus(v);
                    case "sub" -> u.minus(v);
                    case "sdiv" -> op.group(3).equals("2")?u.half(domain):null;
                    default -> null;
                };
            }

            if (form!=null && form.minimum(domain)>=Integer.MIN_VALUE && form.maximum(domain)<=Integer.MAX_VALUE)
                defs.put(name,form);
        }
        if (flag==null) return -1;
        Form a=value(defs,l.next().get(x)), b=value(defs,l.next().get(y));
        if (a==null || b==null || a.minimum(domain)<domain.a || b.maximum(domain)>domain.b) return -1;
        return b.minus(a).minimum(domain);
    }

    static Plan analyze(Loop l,String op) {
        boolean reverse=op.startsWith("sg");
        if (!reverse && !op.startsWith("sl")) return null;
        String x=reverse?l.limit():l.index(), y=reverse?l.index():l.limit();
        if (x.equals(y) || !l.initial().containsKey(x) || !l.initial().containsKey(y)
                || l.instructions().size()>20 || l.initial().size()>4) return null;
        Integer first=constant(l.initial().get(x)), last=constant(l.initial().get(y));
        if (first==null) return null;
        String varying=null;
        int min=0;
        if (last==null) {
            if (!l.initial().get(y).startsWith("%") || first<0 || first>MASK-1024) return null;
            varying=y;
            min=first+1024;
            last=MASK;
        }
        long gap=varying==null?(long)last-first:1024;
        int n=0, max=Math.min(16,144/Math.max(1,l.instructions().size()));
        while (n<max && gap>0 && gap<=(long)last-first) {
            Domain d=new Domain(first,last,gap);
            long left=transfer(l,d,x,y,true), right=transfer(l,d,x,y,false);
            gap=Math.min(left,right);
            n++;
        }
        return n<3?null:new Plan(n,varying,min,MASK);
    }
}

final class TraceLatch {
    final IRGenerator ir;
    TraceLatch(IRGenerator ir) { this.ir=ir; }

    private static final Pattern PTR=Pattern.compile("select i1 (%\\w+), ptr ([^,]+), ptr (\\S+)");
    private static final Pattern GEP=Pattern.compile("getelementptr (\\[\\d+ x i32\\], ptr [^,]+, i32 0, i32 )(%\\w+|-?\\d+)");
    private static final Pattern SAFE=Pattern.compile("(?:(?:add|sub|mul) i32 [^,]+, [^,]+|shl i32 [^,]+, (?:[0-9]|[12][0-9]|3[01]))");

    private static boolean arithmetic(List<String> ops) {
        for (String line:ops) {
            int at=line.indexOf(" = ");
            if (at<=0 || line.contains("undef") || line.contains("poison")) return false;
            String r=line.substring(at+3);
            if (!SAFE.matcher(r).matches() && !COMPARE.matcher(r).matches()) return false;
        }
        return true;
    }

    private static boolean pointsAt(Map<String,String> defs,String p,String base,String index) {
        base="getelementptr "+base;
        if ((base+index).equals(defs.get(p))) return true;
        Matcher pick=PTR.matcher(defs.getOrDefault(p,"")),pos=CHOICE.matcher(defs.getOrDefault(index,""));
        return pick.matches() && pos.matches() && pick.group(1).equals(pos.group(1))
                && (base+pos.group(2)).equals(defs.get(pick.group(2)))
                && (base+pos.group(3)).equals(defs.get(pick.group(3)));
    }

    private BasicBlock create(String kind) {
        return new BasicBlock(kind+ir.optimizedName().substring(6));
    }
    private static String branch(String v,boolean yes,BasicBlock a,BasicBlock b) {
        return "br i1 "+v+", label %"+(yes?a:b).name+", label %"+(yes?b:a).name;
    }
    private static String carry(String seed,BasicBlock pre,String value,BasicBlock from) {
        return " [ "+seed+", %"+pre.name+" ], [ "+value+", %"+from.name+" ]";
    }

    boolean run(Map<String,BasicBlock> blocks,BasicBlock h) {
        if (h.predecessors.size()!=2 || h.lines.size()<3 || h.lines.size()>8) return false;
        String phi=h.lines.get(0);
        int cut=phi.indexOf(" = phi i32 ");
        if (cut<=0) return false;
        String index=phi.substring(0,cut);
        Matcher first=COND.matcher(terminator(h));
        if (!first.matches() || first.group(2).equals(first.group(3))) return false;
        BasicBlock gate=blocks.get(first.group(2));
        if (gate.predecessors.size()!=1 || gate.lines.size()>7) return false;
        Matcher second=COND.matcher(terminator(gate));
        if (!second.matches() || second.group(2).equals(second.group(3))) return false;
        BasicBlock a=blocks.get(second.group(2));
        if (a.predecessors.size()!=1 || a.lines.size()<5 || a.lines.size()>32) return false;
        Matcher more=COND.matcher(terminator(a));
        if (!more.matches() || more.group(2).equals(more.group(3))) return false;
        BasicBlock done=blocks.get(more.group(2)),join=blocks.get(more.group(3));
        boolean go=true;
        if (join.lines.size()==1 && terminator(join).startsWith("ret ")) {
            BasicBlock temp=done;
            done=join;
            join=temp;
        } else go=false;

        if (done.lines.size()!=1 || !terminator(done).matches("ret i32 -?\\d+")
                || join.predecessors.size()!=2 || join.lines.size()>10 ||
                !terminator(join).startsWith("br label %")) return false;
        BasicBlock latch=blocks.get(terminator(join).substring(10));
        if (latch.predecessors.size()!=1 || latch.lines.size()<2 || latch.lines.size()>4
                || !terminator(latch).equals("br label %"+h.name)) return false;
        if (new HashSet<>(List.of(h,gate,a,done,join,latch)).size()!=6) return false;
        String back=edgeValue(phi,latch.name);
        if (back==null) return false;

        List<String> guards=new ArrayList<>(h.lines.subList(1,h.lines.size()-1));
        guards.addAll(gate.lines.subList(0,gate.lines.size()-1));
        if (!arithmetic(guards)) return false;
        Map<String,String> incoming=new LinkedHashMap<>();
        List<String> changed=new ArrayList<>();
        for (String line:join.lines.subList(0,join.lines.size()-1)) {
            int eq=line.indexOf(" = phi ");
            if (eq<1) return false;
            String value=edgeValue(line,a.name);
            if (value==null || value.equals("undef") || value.equals("poison")) return false;
            incoming.put(line.substring(0,eq),value);
            String item="[ "+value+", %"+a.name+" ]";
            String cold=line.replace(item+", ","").replace(", "+item,"");
            if (cold.equals(line)) return false;
            changed.add(cold);
        }
        String next=incoming.get(back);
        if (next==null) return false;
        List<String> writes=new ArrayList<>();
        for (String line:latch.lines.subList(0,latch.lines.size()-1)) {
            if (!WRITE32.matcher(line).matches()) return false;
            writes.add(renameValues(line,incoming));
        }
        Matcher last=WRITE32.matcher(writes.get(writes.size()-1));
        if (!last.matches()) return false;
        Map<String,String> defs=new LinkedHashMap<>();
        for (String line:a.lines.subList(0,a.lines.size()-1)) {
            int at=line.indexOf(" = ");
            if (at<=0 || line.contains("poison") || line.contains("undef")) return false;
            String rhs=line.substring(at+3);
            if (!(GEP.matcher(rhs).matches() || READ32.matcher(line).matches() || COMPARE.matcher(rhs).matches()
                    || CHOICE.matcher(rhs).matches() || PTR.matcher(rhs).matches() || SAFE.matcher(rhs).matches()))
                return false;
            defs.put(line.substring(0,at),rhs);
        }
        boolean matching=false;
        for (String line:a.lines) {
            Matcher load=READ32.matcher(line);
            if (!load.matches()) continue;
            Matcher addr=GEP.matcher(defs.getOrDefault(load.group(2),""));
            if (!addr.matches() || !addr.group(2).equals(index)) continue;
            String root=addr.group(1).substring(addr.group(1).indexOf("ptr ")+4,addr.group(1).indexOf(", i32 0"));
            if (defs.containsKey(root)) continue;
            if (pointsAt(defs,last.group(2),addr.group(1),next)) {
                matching=true;
                break;
            }
        }
        if (!matching) return false;

        BasicBlock init=create("p6hot"),again=create("p6continue");
        List<String> body=new ArrayList<>();
        Map<String,String> forward=new LinkedHashMap<>(),restart=new LinkedHashMap<>();
        Set<String> tests=new LinkedHashSet<>();
        tests.add(index);
        for (String line:guards) tests.add(line.substring(0,line.indexOf(" = ")));
        String access=String.join("\n",a.lines)+"\n"+next+"\n"+String.join("\n",writes);
        Matcher used=REGISTER.matcher(access);
        while (used.find()) if (tests.contains(used.group())) forward.computeIfAbsent(used.group(),k->ir.optimizedName());
        String n=renameValues(next,forward);
        restart.put(index,n);
        for (String line:guards) restart.put(line.substring(0,line.indexOf(" = ")),ir.optimizedName());
        for (var e:forward.entrySet()) {
            String v=e.getKey();
            String type=guards.stream().anyMatch(t->t.startsWith(v+" = icmp "))?"i1":"i32";
            body.add(e.getValue()+" = phi "+type+carry(v,init,restart.get(v),again));
        }
        init.lines.add("br label %"+a.name);
        for (var e:defs.entrySet()) {
            String v=e.getKey();
            body.add(v+" = "+renameValues(e.getValue(),forward));
        }
        body.add(branch(renameValues(more.group(1),forward),go,again,done));
        for (String w:writes) again.lines.add(renameValues(w,forward));
        for (String guard:guards) again.lines.add(renameValues(guard,restart));
        String ok=ir.appendInstruction(again.lines,"select i1 "+renameValues(first.group(1),restart)+
                ", i1 "+renameValues(second.group(1),restart)+", i1 false");
        again.lines.add(branch(ok,true,a,h));

        h.lines.set(0,phi+", [ "+n+", %"+again.name+" ]");
        gate.lines.set(gate.lines.size()-1,"br i1 "+second.group(1)+", label %"+init.name+", label %"+second.group(3));
        a.lines=body;
        changed.add(terminator(join));
        join.lines=changed;
        Map<String,BasicBlock> order=new LinkedHashMap<>();
        for (BasicBlock b:blocks.values()) {
            if (b==a) order.put(init.name,init);
            order.put(b.name,b);
            if (b==a) order.put(again.name,again);
        }
        blocks.clear();
        blocks.putAll(order);
        return true;
    }
}

final class UnwindLoop {
    private static final Pattern SIG=Pattern.compile("define i32 @(\\w+)\\(((?:i32|ptr) %arg\\d+(?:, (?:i32|ptr) %arg\\d+)*)\\) \\{");
    private final IRGenerator ir;
    UnwindLoop(IRGenerator ir) { this.ir=ir; }

    private boolean arm(List<String> lines) {
        if (lines.isEmpty() || !lines.get(lines.size()-1).startsWith("ret i32 ")) return false;
        for (String s:lines)
            if (s.endsWith(":") || s.startsWith("br ") || s.contains(" = phi ") ||
                    s.contains("alloca ") || s.contains("undef") || s.contains("poison")) return false;
        return true;
    }

    private String invert(String pred) {
        return switch(pred) {
            case "slt" -> "sge"; case "sle" -> "sgt";
            case "sgt" -> "sle"; case "sge" -> "slt";
            case "eq" -> "ne"; default -> "eq";
        };
    }
    private String swap(String pred) {
        return switch(pred) {
            case "slt" -> "sgt"; case "sle" -> "sge";
            case "sgt" -> "slt"; case "sge" -> "sle";
            default -> pred;
        };
    }

    private String endpoint(List<String> dst,String input,String limit,int step) {
        if (Math.abs(step)==1) return limit;
        long k=Math.abs(step);
        String a=ir.appendInstruction(dst,"sext i32 "+input+" to i64");
        String b=ir.appendInstruction(dst,"sext i32 "+limit+" to i64");
        String distance=ir.appendInstruction(dst,"sub i64 "+(step<0?a+", "+b:b+", "+a));
        String rounded=ir.appendInstruction(dst,"add i64 "+distance+", "+(k-1));
        String trips=ir.appendInstruction(dst,"sdiv i64 "+rounded+", "+k);
        String delta=ir.appendInstruction(dst,"mul i64 "+trips+", "+step);
        String finalValue=ir.appendInstruction(dst,"add i64 "+a+", "+delta);
        return ir.appendInstruction(dst,"trunc i64 "+finalValue+" to i32");
    }

    List<String> apply(String header,List<String> lines) {
        if (lines.size()<9 || lines.size()>70 || !lines.get(0).equals("entry:")) return lines;
        Matcher sig=SIG.matcher(header),br=COND.matcher(lines.get(2));
        if (!sig.matches() || !br.matches() || !lines.get(1).startsWith(br.group(1)+" = ")) return lines;
        Matcher cmp=COMPARE.matcher(lines.get(1).substring(br.group(1).length()+3));
        if (!cmp.matches()) return lines;
        int yes=lines.indexOf(br.group(2)+":"), no=lines.indexOf(br.group(3)+":");
        if (Math.min(yes,no)!=3 || yes==no) return lines;
        int split=Math.max(yes,no), call=-1;
        String prefix=" = call i32 @"+sig.group(1)+"(";
        for (int i=4;i<lines.size();i++) if (lines.get(i).contains(prefix)) {
            if (call>=0) return lines;
            call=i;
        }
        if (call<0) return lines;
        List<String> first=lines.subList(4,split),second=lines.subList(split+1,lines.size());
        if (!arm(first) || !arm(second)) return lines;
        boolean recursiveFirst=call<split, enterTrue=recursiveFirst==(yes<no);
        List<String> base=recursiveFirst?second:first;
        List<String> after=lines.subList(call+1,recursiveFirst?split:lines.size());
        List<String> before=lines.subList(recursiveFirst?4:split+1,call);
        String instruction=lines.get(call);
        int at=instruction.indexOf(prefix);
        String[] args=instruction.substring(at+prefix.length(),instruction.length()-1).split(", ");
        String[] formals=sig.group(2).split(", ");
        if (args.length!=formals.length) return lines;
        String coord=null,update=null;
        for (int i=0;i<args.length;i++) if (!args[i].equals(formals[i])) {
            if (coord!=null || !args[i].startsWith("i32 ")) return lines;
            coord=formals[i].substring(4);
            update=args[i].substring(4);
        }
        if (coord==null) return lines;
        int step=0;
        for (String s:before) {
            int eq=s.indexOf(" = ");
            if (eq<0) return lines;
            String rhs=s.substring(eq+3);
            Matcher bin=BINARY.matcher(rhs);
            if (!bin.matches() || !(bin.group(1).equals("add") || bin.group(1).equals("sub")
                    || bin.group(1).equals("mul"))) return lines;
            if (!s.substring(0,eq).equals(update)) continue;
            if (!bin.group(2).equals(coord) || bin.group(1).equals("mul")) return lines;
            Integer k=constant(bin.group(3));
            if (k==null || k==Integer.MIN_VALUE) return lines;
            step=bin.group(1).equals("add")?k:-k;
        }
        if (step==0) return lines;
        boolean left=coord.equals(cmp.group(2));
        if (!left && !coord.equals(cmp.group(3))) return lines;
        String limit=cmp.group(left?3:2);
        Integer bound=constant(limit);
        if (limit.equals(coord) || (bound==null && !limit.matches("%arg\\d+"))) return lines;
        String pred=left?cmp.group(1):swap(cmp.group(1));
        if (!enterTrue) pred=invert(pred);
        boolean unequal=pred.equals("ne");
        if (unequal) {
            if (Math.abs(step)!=1) return lines;
        } else {
            if (!pred.startsWith(step<0?"sg":"sl")) return lines;

            if (bound==null && (pred.endsWith("e") || Math.abs(step)!=1)) return lines;
            if (bound!=null) {
                long stop=(long)bound+(pred.endsWith("e")?(step<0?-1:1):0);
                long far=stop+step-(step<0?-1:1);
                if (far<Integer.MIN_VALUE || far>Integer.MAX_VALUE) return lines;
                limit=Long.toString(stop);
            }
        }

        List<String> out=new ArrayList<>(lines.subList(0,2));
        String end=endpoint(out,coord,limit,step);
        String bottom=ir.appendInstruction(out,"select i1 "+br.group(1)+", i32 "
                +(enterTrue?end+", i32 "+coord:coord+", i32 "+end));
        Map<String,String> leaf=Map.of(coord,bottom,br.group(1),Boolean.toString(!enterTrue));
        for (String line:base.subList(0,base.size()-1)) out.add(renameValues(line,leaf));
        String seed=renameValues(base.get(base.size()-1).substring(8),leaf);
        String head="p6unwind"+ir.optimizedName().substring(1);
        String body=head+"body",exit=head+"end";
        String index=ir.optimizedName(), next=ir.optimizedName(), acc=ir.optimizedName();
        Map<String,String> frame=Map.of(coord,next,instruction.substring(0,at),acc,br.group(1),Boolean.toString(enterTrue));
        String result=renameValues(after.get(after.size()-1).substring(8),frame);
        out.add("br label %"+head);
        out.add(head+":");
        out.add(index+" = phi i32 [ "+bottom+", %entry ], [ "+next+", %"+body+" ]");
        out.add(acc+" = phi i32 [ "+seed+", %entry ], [ "+result+", %"+body+" ]");
        String condition=ir.appendInstruction(out,"icmp "+(unequal?"ne":step<0?"slt":"sgt")+" i32 "+index+", "+coord);
        out.add("br i1 "+condition+", label %"+body+", label %"+exit);
        out.add(body+":");
        out.add(next+" = add i32 "+index+", "+(-step));
        for (String line:before) out.add(renameValues(line,frame));
        for (String line:after.subList(0,after.size()-1)) out.add(renameValues(line,frame));
        out.add("br label %"+head);
        out.add(exit+":");
        out.add("ret i32 "+acc);
        return out;
    }
}

final class WinnerReuse {
    private final IRGenerator ir;
    WinnerReuse(IRGenerator ir) { this.ir=ir; }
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
        private String emit(String rhs) { return ir.appendInstruction(out,rhs); }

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
            String v=ir.optimizedName(),p=ir.optimizedName(),limit=ir.optimizedName();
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
            storage=ir.optimizedName();
            blocks.get("entry").lines.add(0,storage+" = alloca "+type+", align 16");
            String fresh=ir.optimizedName(),previous=ir.optimizedName();
            r.outer.lines.add(0,fresh+" = phi i1 [ true, %"+r.start.name+" ], [ false, %"+exit.name+" ]");
            r.outer.lines.add(0,carried(previous,Integer.toString(first),r.start,w.position(),exit));
            out=pre.lines;
            out.remove(out.size()-1);
            String delta=emit("sub i32 "+(step>0?previous+", "+first:first+", "+previous));
            String within=emit("icmp ule i32 "+delta+", "+((count-1L)*Math.abs(step)));
            String safe=emit("select i1 "+within+", i32 "+delta+", i32 0");
            String dirty=emit("udiv i32 "+safe+", "+(GROUP*Math.abs(step)));

            String score=ir.optimizedName(),bound=ir.optimizedName();
            String weak=minimum?"sle":"sge";
            String beats=emit("icmp "+weak+" i32 "+score+", "+bound);
            String against=w.last()?weak:w.predicate();
            String chosen=emit("icmp "+against+" i32 "+score+", "+l.initial().get(w.value()));
            String cached=emit("and i1 "+beats+", "+chosen);
            out.add("br i1 "+cached+", label %"+l.head().name+", label %"+build.name);

            out=build.lines;
            String id=ir.optimizedName(),next=ir.optimizedName();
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
            String node=ir.optimizedName(),prior=ir.optimizedName();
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
        return new BasicBlock(prefix+ir.optimizedName().substring(1));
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

        Span range=ir.loadRange(w.candidate());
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
        for (String name:plan.state.keySet()) m.put(name,ir.optimizedName());
        for (String line:plan.body) {
            int at=line.indexOf(" = ");
            if (at>0) m.put(line.substring(0,at),ir.optimizedName());
        }
        m.put(w.position(),l.initial().get(w.position()));
        m.put(w.value(),renameValues(l.initial().get(w.value()),m));
        m.put(l.index(),Integer.toString(after));
        m.put(l.condition(),"false");
        for (var e:plan.state.entrySet())
            guard.lines.add(carried(m.get(e.getKey()),e.getValue(),exit,renameValues(e.getValue(),m),work));
        String more=ir.appendInstruction(guard.lines,renameValues(plan.cmp,m));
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
        String done=ir.appendInstruction(exit.lines,"icmp "+cmp+" i32 "+best+", "+plan.limit);
        if (plan.modulus!=0) {
            String start=plan.stateKey;
            if (plan.minimum)
                start=ir.appendInstruction(exit.lines,"add i32 "+start+", "+(plan.modulus-1));
            String sign=ir.appendInstruction(exit.lines,"icmp ult i32 "+start+", "+plan.modulus);
            String zero=ir.appendInstruction(exit.lines,"icmp "+cmp+" i32 "+best+", 0");
            String extra=ir.appendInstruction(exit.lines,"and i1 "+sign+", "+zero);
            done=ir.appendInstruction(exit.lines,"or i1 "+done+", "+extra);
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
        Winner w=ir.indexedExtremum(l,step<0);
        if (w==null) return null;
        Carry r=tracked(blocks,l,w,exit);
        if (r==null) return null;

        if (!treeUsed && count>=512 && (count>=2048 || constant(r.value)==null) && count<=131072L)
            return new PartialRanks(l,w,r,first,step,(int)count).expand(blocks,exit,(int)after);
        boolean displaced=ir.firstWins(l,w);
        Integer seed=constant(l.initial().get(w.position()));
        boolean separate=seed!=null && (seed<Math.min(first,last) || seed>Math.max(first,last));

        Finish closure=!displaced && separate && count<=96 && r.score==null
                && (count>=5 || constant(l.initial().get(w.value()))!=null)
                ?finishPlan(l,w,r,exit):null;
        if (closure==null && (!displaced && count<9 || count<6 && constant(r.value)!=null)) return null;
        ir.forwardWinner(l,w,exit,displaced);
        BasicBlock pre=l.before(),join=l.head(),body=l.body();
        BasicBlock begin=block("p6refresh"),miss=block("p6rescan");
        boolean minimum=w.predicate().equals("slt");
        String weak=minimum?"sle":"sge";
        String fail=minimum?"1":"-1";
        String previous=ir.optimizedName(),position=ir.optimizedName(),bound=ir.optimizedName();
        pre.lines.remove(pre.lines.size()-1);
        String ready=ir.appendInstruction(pre.lines,"icmp "+weak+" i32 "+previous+", "+bound);
        pre.lines.add("br i1 "+ready+", label %"+join.name+", label %"+begin.name);
        begin.lines.add("br label %"+miss.name);

        Map<String,String> local=new LinkedHashMap<>();
        for (String k:l.initial().keySet()) local.put(k,ir.optimizedName());
        String test=l.condition();
        local.put(test,ir.optimizedName());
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
        String value=displaced?w.value():ir.optimizedName(),index=displaced?w.position():ir.optimizedName();
        String limit=ir.optimizedName();
        code.add(carried(value,previous,pre,local.get(w.value()),miss));
        code.add(carried(index,position,pre,local.get(w.position()),miss));
        code.add(carried(limit,bound,pre,local.get(w.value()),miss));
        String next=r.value;
        String endLine=exit.lines.remove(exit.lines.size()-1);
        if (r.score!=null)
            next=ir.appendInstruction(exit.lines,renameValues(r.score,Map.of(r.cell,next,l.index(),index)));
        if (!displaced) {

            String pred=w.last()?weak:w.predicate();
            String initial=l.initial().get(w.value());
            String take=ir.appendInstruction(code,"icmp "+pred+" i32 "+value+", "+initial);
            String pick="select i1 "+take+", i32 ";
            code.add(w.value()+" = "+pick+value+", i32 "+initial);
            code.add(w.position()+" = "+pick+index+", i32 "+l.initial().get(w.position()));
            if (separate) next=ir.appendInstruction(exit.lines,pick+next+", i32 "+value);
            else {
                next=ir.appendInstruction(exit.lines,pick+next+", i32 "+fail);
                limit=ir.appendInstruction(exit.lines,pick+limit+", i32 0");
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
