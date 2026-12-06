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
        String[] lines = module.split("\n");
        for (int i = 0; i < lines.length; i++) {
            output.append(lines[i]).append('\n');
            if (!lines[i].startsWith("define ")) continue;
            List<String> body = new ArrayList<>();
            while (!lines[++i].equals("}")) body.add(lines[i].trim());
            output.append(optimizeFunction(body)).append("}\n");
        }
        return output.toString();
    }

    private String optimizeFunction(List<String> body) {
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
                || rhs.startsWith("icmp ") || rhs.startsWith("zext ") || rhs.startsWith("getelementptr ");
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
                List<String> kept = new ArrayList<>();
                for (String line : block.lines) {
                    int equals = line.indexOf(" = ");
                    if (equals < 0) {
                        kept.add(replaceValues(line, aliases));
                        continue;
                    }
                    String name = line.substring(0, equals);
                    String rhs = replaceValues(line.substring(equals + 3), aliases);
                    String replacement = rhs.startsWith("phi ") ? trivialPhi(name, rhs) : null;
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
