# Q478 · Effective enumeration of integral objects via period maps

[论文PDF](paper.pdf) · [逐节覆盖与核验记录](Lean/README.md) · [相对核验版的源码变化](changes.txt)

## 交接说明 · 2026-12-15

全文形式化进行中。先读论文的定义1.1、1.2及主定理，再对照覆盖表检查各入口保留的假设。建议从以下三条线分工。

1. **周期映射与对数一般型**。从[WordStep](Lean/Bridge434/PositiveWordStep.lean)反查[枚举归约](Lean/Bridge434/PositiveWordEnumerate.lean)。为每个正维、约化、饱和的闭子空间构造所需的覆盖与边界数据。检查周期映射给出的变分、局部单值作用和全局截面如何满足这些条件。可复用[周期作用](Lean/Bridge434/PositivePeriodAction.lean)和[局部延拓](Lean/Bridge434/PositiveCornerAtlas.lean)。
2. **整点与下降**。从[SplitBatches](Lean/Bridge434/SplitBatches.lean)与[SplitExact](Lean/Bridge434/SplitExact.lean)核对扭曲分类，把图册上的数据与原文DM栈的整对象及同构类对应起来。
3. **主定理与应用**。逐项检查输入的有效表示，接入[命题2.2](Lean/Bridge434/EquationCut.lean)，再核对第6、7节各自需要的几何输入。每次合入请同时给出原文位置、Lean声明、显式前提、构建日志和公理输出。

## 环境与复核

- 在Lean目录用Lean 4.36.0运行 `lake build Q478` 和 `lake env lean Audit.lean`，检查[主库](Lean/Q478.lean)。版本由[工具链](Lean/lean-toolchain)和[Lake配置](Lean/lakefile.toml)固定。
- [Bridge434](Lean/Bridge434)使用Lean 4.34.1。先按覆盖表的“4.34.1共同构建”准备指定提交的Mathlib和openai/math，用相同版本重建主库。参考[外部依赖脚本](Lean/external.py)、[模块构建脚本](Lean/Bridge434/compile434.py)与[合并入口](Lean/Bridge434/Combined478.lean)。脚本含原VPS绝对路径，换机器时需配置目录和LEAN_PATH。两个版本的olean必须分开。
- 核验版包含主库111个模块和[桥接清单](Lean/Bridge434/bridge.sha256)中的1017个模块。日志与回放对应这批文件。新增文件需单独检查，接入合并入口后重新编译、输出公理并回放。检查定理时同时阅读声明中的前提。
- 在本目录运行 `sha256sum -c current.sha256` 可核对PDF与当前全部Lean源码。在Lean/Bridge434目录运行 `sha256sum -c bridge.sha256` 可核对原核验清单。
