package impl;

import generated.Splc;
import generated.SplcBaseVisitor;
import java.util.*;
import static impl.IR.*;

// The only public entry point. Lower the parse tree first, then optimize the complete module.
public class IRGenerator extends SplcBaseVisitor<Void> {
    private final StringBuilder ir = new StringBuilder();
    private final StringBuilder allocations = new StringBuilder();
    private final Map<String, Type> structs = new LinkedHashMap<>();
    private final Map<String, Function> functions = new LinkedHashMap<>();
    private final Deque<Map<String, Value>> scopes = new ArrayDeque<>();
    private int nextValue;
    private int nextLabel;
    private String currentLabel;
    private boolean terminated;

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
        return new Optimizer(nextValue, structs).optimize(ir.toString());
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
}
