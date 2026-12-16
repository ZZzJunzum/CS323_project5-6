# CS323 Project 6 · V10

这个目录可以独立构建和运行 SPL 编译器。课程提供了词法分析器、驱动程序、运行库、构建脚本和公开样例。V10 在 `src/main/java/impl/` 下用 14 个 Java 文件实现 IR 生成与优化。

[**阅读《SPL 编译器架构与方法索引》PDF**](docs/architecture.pdf) · [LaTeX 源文件](docs/architecture.tex)

前 8 页展示整体架构、两轮优化、局部变量与分支的 IR 对照、循环变换和运行样例。第 9–36 页按文件列出类型职责和方法用途。下载 PDF 后可使用页眉导航，点击方法名可查看 [V10 对应版本](https://github.com/ZZzJunzum/CS323_project5-6/tree/e645bb60081a5f9bea03398b6a6a5fe41988c72d/Project6/src/main/java) 的源码行。

在 `Project6/docs/` 中连续运行两次 `xelatex architecture.tex` 即可重建正文、流程图和书签。需要含 CTeX、TikZ、TeX Gyre Heros 和 Inconsolata 的 TeX 环境。中文优先使用 Noto Sans SC 静态字体，未安装时回退到 Fandol。文档不计入课程提交包。

[本仓库的原始 starter](https://github.com/ZZzJunzum/CS323_project5-6/tree/4287495c98d79148eeb7ba9b4e9dd730b05febcb/Project6) 保留全部 18 个原文件，对应[课程仓库的 project6 版本](https://github.com/sqlab-sustech/CS323-Compilers-2026F-Projects/tree/1b545fdf381cda38a283ca065ffe7aca9e4f1b59)。当前版本用 V10 替换了原来的 `IRGenerator.java` 占位实现，保留其余 17 个文件。`Splc.g4` 与原版逐字节相同。

## 构建和运行

在 Linux 或课程虚拟机中使用 JDK 17 或更高版本、GNU Make、Python 3、Clang 19 和 ANTLR 4.13.2 complete JAR。仓库不包含第三方二进制依赖。在仓库根目录进入 `Project6`，将 `ANTLR_JAR` 设为已有 JAR 的绝对路径。

```bash
cd Project6
export ANTLR_JAR=/path/to/antlr-4.13.2-complete.jar
make test
```

`make test` 会重新生成 ANTLR 解析器，构建 `target/project.jar`，检查测试协议与公开数据，然后执行公开样例。Makefile 默认读取 `/usr/local/share/antlr/antlr.jar`。如需指定其他 Clang 可执行文件，设置环境变量 `P6_CLANG`。

```bash
# 直接复用上一步生成的 JAR
java -cp "target/project.jar:$ANTLR_JAR" Main --emit-ir examples/sample.spl
java -cp "target/project.jar:$ANTLR_JAR" Main --run-spl examples/sample.spl < examples/sample.stdin
```

也可以使用 `make ir SOURCE=examples/sample.spl` 或 `make run SOURCE=examples/sample.spl STDIN=examples/sample.stdin`。这两个目标会重新构建。

## 源码阅读顺序

1. [Main.translate](src/main/java/Main.java#L25) 通过 [SplLexer.g4](SplLexer.g4) 和 [Splc.g4](Splc.g4) 生成的词法分析器与解析器构造语法树。
2. [IRGenerator.generate](src/main/java/impl/IRGenerator.java#L25) 访问语法树，产生初始 LLVM IR，再把模块交给 [Optimizer.optimize](src/main/java/impl/Optimizer.java#L38)。
3. [IR](src/main/java/impl/IR.java) 提供基本块、Phi、循环和区间等公共结构。[SsaBuilder](src/main/java/impl/Optimizer.java#L275) 将适合的局部整型变量提升为 SSA 值。
4. [Optimizer.optimizeFunction](src/main/java/impl/Optimizer.java#L92) 负责函数内的两轮处理。第一轮先简化函数，两轮之间处理调用点，第二轮再做循环、算术和最终控制流优化。

| 模块 | 主要职责 |
| --- | --- |
| [CallOptimizer](src/main/java/impl/CallOptimizer.java) | 内联、常量实参特化、尾递归改写和递归缓存 |
| [ControlFlow](src/main/java/impl/ControlFlow.java) · [BranchOptimizer](src/main/java/impl/BranchOptimizer.java) | 化简分支、复用内存读写与公共表达式、删除死代码 |
| [RangeAnalysis](src/main/java/impl/RangeAnalysis.java) · [Arithmetic](src/main/java/impl/Arithmetic.java) | 推导变量区间，改写乘法、除法和取余 |
| [LoopOptimizer](src/main/java/impl/LoopOptimizer.java) · [LoopRotation](src/main/java/impl/LoopRotation.java) | 识别循环、选择展开方式、调整循环入口与回边 |
| [Vectorizer](src/main/java/impl/Vectorizer.java) | 检查内存依赖，生成四路整数向量与标量收尾路径 |
| [WinnerReuse](src/main/java/impl/WinnerReuse.java) | 复用极值与增量更新归约结果 |
| [Recurrences](src/main/java/impl/Recurrences.java) · [CycleReduction](src/main/java/impl/CycleReduction.java) | 合并可证明等价的递推更新，按周期处理重复工作 |

[运行库](runtime/runtime.c) 实现输入、输出、整数幂和程序入口。[公开样例](examples/) 与 [打包格式的公开用例](testcases/project6/) 由 [课程脚本](scripts/) 校验。

## 复现 V10 提交包

```bash
python3 tools/pack.py
```

[打包脚本](tools/pack.py) 只收录 `Splc.g4` 和 `src/main/java/impl/` 中的 14 个 Java 文件，使用 ZIP BZIP2 压缩。原始 V10 的 `submission.zip` 为 126,844 字节，SHA-256 为 `23fdf18b30af7511667f0c9c41eedb70de25f71daccefe9ce39a2011e56f136a`。

已有同名文件时，脚本会检查内容并保留原文件。可用 `python3 tools/pack.py --out candidate.zip` 指定另一条输出路径。课程原版 `make handin` 使用不同的压缩方式，会覆盖 `submission.zip`，生成的 ZIP 大小和校验值会不同。

[oj-compile.sh](oj-compile.sh) 支持在本地走课程安装流程。使用带 ZIP 参数的模式时，安装脚本会替换当前目录的 `Splc.g4` 和 `src/main/java/impl/`，请在干净副本中运行。

```bash
bash oj-compile.sh submission.zip "$ANTLR_JAR"
```
