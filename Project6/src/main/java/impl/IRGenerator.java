package impl;

import generated.Splc;
import generated.SplcBaseVisitor;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Deque;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.HashSet;
import java.util.LinkedHashSet;
import java.util.Set;
import java.util.regex.Matcher;
import java.util.regex.Pattern;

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

    @Override public Void visitIfStatement(Splc.IfStatementContext ctx) {
        String condition = truth(expression(ctx.expression()));
        String yes = label();
        String no = label();
        String done = label();
        branch(condition, yes, no);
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
        branch(truth(expression(ctx.expression())), body, done);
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
    private static final Pattern REGISTER = Pattern.compile("%[A-Za-z_.$][A-Za-z0-9_.$]*");
    private static final Pattern TARGET = Pattern.compile("label %([A-Za-z0-9_.$]+)");
    private static final Pattern SLOT = Pattern.compile("(%v[0-9]+) = alloca i32");
    private static final Pattern LOAD = Pattern.compile("(%v[0-9]+) = load i32, ptr (%v[0-9]+)");
    private static final Pattern STORE = Pattern.compile("store i32 ([^,]+), ptr (%v[0-9]+)");
    private static final Pattern INCOMING = Pattern.compile("\\[ ([^,]+), %([^ ]+) \\]");
    private static final Pattern BINARY = Pattern.compile("(add|sub|mul|sdiv|srem|shl) i32 ([^,]+), (.+)");
    private static final Pattern COMPARE = Pattern.compile("icmp (eq|ne|slt|sle|sgt|sge) i32 ([^,]+), (.+)");
    private static final Pattern EXTEND = Pattern.compile("zext i1 (.+) to i32");
    private int nextPhi;
    private int nextOptimized;

    private static final class BasicBlock {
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

    private String optimize(String module) {
        StringBuilder output = new StringBuilder();
        Map<String, InlineFunction> candidates = new LinkedHashMap<>();
        String[] lines = module.split("\n");
        for (int i = 0; i < lines.length; i++) {
            output.append(lines[i]).append('\n');
            if (!lines[i].startsWith("define ")) continue;
            String header = lines[i];
            List<String> body = new ArrayList<>();
            while (!lines[++i].equals("}")) body.add(lines[i].trim());
            nextOptimized = 0;
            String optimized = optimizeFunction(body, false);
            List<String> expanded = inlineCalls(optimized, candidates);
            optimized = optimizeFunction(expanded, true);
            registerInline(header, optimized, candidates);
            output.append(optimized).append("}\n");
        }
        return output.toString();
    }

    private String optimizeFunction(List<String> body, boolean finish) {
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
        hoistInvariants(blocks);
        simplify(blocks.values(), aliases);
        if (finish) {
            lowerConstantDivision(blocks.values());
            reduceConstantMultiplication(blocks.values());
            simplify(blocks.values(), aliases);
            eliminateDead(blocks.values());
            unrollLoops(blocks);
            simplify(blocks.values(), aliases);
        }
        eliminateCommonExpressions(blocks, aliases);
        simplify(blocks.values(), aliases);
        eliminateDead(blocks.values());
        StringBuilder output = new StringBuilder();
        for (BasicBlock block : blocks.values()) {
            output.append(block.name).append(":\n");
            for (String line : block.lines) output.append("  ").append(line).append('\n');
        }
        return output.toString();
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

    private Integer constant(String value) {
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
                || rhs.startsWith("lshr ") || rhs.startsWith("and ") || rhs.startsWith("xor ");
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
                    if (rhs.startsWith("call ")) memory.clear();
                    if (rhs.startsWith("load ")) replacement = memory.putIfAbsent(rhs.substring(5), name);
                    if (replacement == null) {
                        rhs = fold(rhs, booleans);
                        if (!rhs.contains(" ")) replacement = rhs;
                        else if (reusable(rhs)) replacement = expressions.putIfAbsent(rhs, name);
                    }
                    if (replacement != null && !replacement.equals(name)) aliases.put(name, replacement);
                    else kept.add(name + " = " + rhs);
                }
                if (!kept.equals(block.lines)) changed = true;
                block.lines = kept;
            }
        } while (changed);
    }

    private record InlineFunction(List<String> parameters, List<String> lines, String result) {}

    private String optimizedName() { return "%p6opt" + nextOptimized++; }

    private String appendInstruction(List<String> lines, String rhs) {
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
            if (!line.contains(" = ") || line.contains(" = call ") || line.contains(" = alloca ")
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
            for (String instruction : function.lines())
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

    private String renameValues(String text, Map<String, String> names) {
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

    private void hoistInvariants(Map<String, BasicBlock> blocks) {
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
        List<String> heads = new ArrayList<>(loops.keySet());
        heads.sort((a, b) -> Integer.compare(loops.get(a).size(), loops.get(b).size()));
        for (String head : heads) {
            Set<String> loop = loops.get(head);
            List<BasicBlock> outside = new ArrayList<>();
            for (BasicBlock predecessor : blocks.get(head).predecessors)
                if (!loop.contains(predecessor.name)) outside.add(predecessor);
            if (outside.size() != 1 || !successors(outside.get(0)).equals(List.of(head))) continue;
            BasicBlock preheader = outside.get(0);
            Set<String> loopDefinitions = new HashSet<>();
            for (String name : loop) for (String line : blocks.get(name).lines) {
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
                        boolean invariant = reusable(rhs) && !rhs.startsWith("sdiv ") && !rhs.startsWith("srem ");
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
                String previous = reusable(rhs) ? expressions.putIfAbsent(expressionKey(rhs), name) : null;
                if (previous != null) aliases.put(name, canonical(previous, aliases));
                else kept.add(name + " = " + rhs);
            }
            block.lines = kept;
            available.put(block.name, expressions);
        }
    }

    private void reduceConstantMultiplication(java.util.Collection<BasicBlock> blocks) {
        for (BasicBlock block : blocks) {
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

    private void lowerConstantDivision(java.util.Collection<BasicBlock> blocks) {
        for (BasicBlock block : blocks) {
            List<String> result = new ArrayList<>();
            for (String line : block.lines) {
                Matcher division = Pattern.compile("(%[A-Za-z0-9_]+) = (sdiv|srem) i32 ([^,]+), (-?[0-9]+)").matcher(line);
                if (!division.matches()) { result.add(line); continue; }
                Integer divisor = constant(division.group(4));
                if (divisor == null || divisor == 0) { result.add(line); continue; }
                String x = division.group(3);
                long magnitude = Math.abs((long) divisor);
                String quotient;
                if (magnitude == 1) quotient = x;
                else if ((magnitude & (magnitude - 1)) == 0) {
                    int shift = Long.numberOfTrailingZeros(magnitude);
                    String sign = appendInstruction(result, "ashr i32 " + x + ", 31");
                    String bias = appendInstruction(result, "and i32 " + sign + ", " + (magnitude - 1));
                    String adjusted = appendInstruction(result, "add i32 " + x + ", " + bias);
                    quotient = appendInstruction(result, "ashr i32 " + adjusted + ", " + shift);
                } else {
                    int shift = 31 + (64 - Long.numberOfLeadingZeros(magnitude - 1));
                    long multiplier = ((1L << shift) + magnitude - 1) / magnitude;
                    int commonShift = Long.numberOfTrailingZeros(multiplier);
                    multiplier >>= commonShift;
                    shift -= commonShift;
                    String wide = appendInstruction(result, "sext i32 " + x + " to i64");
                    String product = appendInstruction(result, "mul i64 " + wide + ", " + multiplier);
                    String shifted = appendInstruction(result, "ashr i64 " + product + ", " + shift);
                    String narrow = appendInstruction(result, "trunc i64 " + shifted + " to i32");
                    String sign = appendInstruction(result, "lshr i32 " + x + ", 31");
                    quotient = appendInstruction(result, "add i32 " + narrow + ", " + sign);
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

    private void unrollLoops(Map<String, BasicBlock> blocks) {
        rebuildPredecessors(blocks);
        List<BasicBlock> original = new ArrayList<>(blocks.values());
        for (BasicBlock header : original) {
            if (header.predecessors.size() != 2) continue;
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
            if (!initial.containsKey(induction) || initial.containsKey(limit)) continue;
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
            Integer step = constant(addition.group(3));
            if (step == null) continue;
            if (addition.group(1).equals("sub")) step = -step;
            else if (!addition.group(1).equals("add")) continue;
            if (!((step > 0 && (predicate.equals("slt") || predicate.equals("sle")))
                    || (step < 0 && (predicate.equals("sgt") || predicate.equals("sge"))))) continue;
            BasicBlock fastHeader = new BasicBlock("p6u" + nextOptimized++);
            BasicBlock fastBody = new BasicBlock("p6u" + nextOptimized++);
            Map<String, String> fastNames = new LinkedHashMap<>();
            for (String name : initial.keySet()) fastNames.put(name, optimizedName());
            Map<String, String> state = new LinkedHashMap<>(fastNames);
            int factor = 4;
            for (int iteration = 0; iteration < factor; iteration++) {
                Map<String, String> names = new LinkedHashMap<>(state);
                for (String line : body.lines) {
                    int equals = line.indexOf(" = ");
                    if (equals >= 0) names.put(line.substring(0, equals), optimizedName());
                }
                for (int i = 0; i < body.lines.size() - 1; i++) fastBody.lines.add(renameValues(body.lines.get(i), names));
                state = new LinkedHashMap<>();
                for (String name : initial.keySet()) state.put(name, renameValues(next.get(name), names));
            }
            fastBody.lines.add("br label %" + fastHeader.name);
            for (String name : initial.keySet()) fastHeader.lines.add(fastNames.get(name) + " = phi i32 [ "
                    + initial.get(name) + ", %" + preheader.name + " ], [ " + state.get(name) + ", %" + fastBody.name + " ]");
            String wideIndex = appendInstruction(fastHeader.lines, "sext i32 " + fastNames.get(induction) + " to i64");
            String finalIndex = appendInstruction(fastHeader.lines, "add i64 " + wideIndex + ", " + ((long) (factor - 1) * step));
            String wideLimit = appendInstruction(fastHeader.lines, "sext i32 " + limit + " to i64");
            String guard = appendInstruction(fastHeader.lines, "icmp " + predicate + " i64 " + finalIndex + ", " + wideLimit);
            fastHeader.lines.add("br i1 " + guard + ", label %" + fastBody.name + ", label %" + header.name);
            preheader.lines.set(preheader.lines.size() - 1, "br label %" + fastHeader.name);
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
            rebuildPredecessors(blocks);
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
