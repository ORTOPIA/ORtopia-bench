# 独立回放 Lean 证明

[modules.json](modules.json) 列出 24 个题目模块和 8 个引理模块，以及每个模块的源码校验值和待检查的定理名。回放结果仅说明该模块中列出的定理是否通过检查。新提交的模型请使用 [Lean 评测入口](../../../../lean/README.zh-CN.md)。

在当前目录运行以下命令。请将路径替换为已编译的 mathlib 4.8.0 目录，并确保 `lean` 指向 Lean 4.8.0。也可用 `--lean` 指定可执行文件。

```sh
python replay.py P0520 --mathlib /path/to/mathlib
python replay.py ObjectiveUnits --mathlib /path/to/mathlib
```

程序先检查源码的 SHA-256，再在临时目录中编译证明并检查定理依赖的公理。每次 Lean 编译的时限为 3600 秒。`BusinessReformulation` 和 `ObjectiveUnits` 需要仓库的 [ModelJudge.lean](../../../../lean/lean_equivalence/ModelJudge.lean)。请保留仓库的目录结构。

成功时程序输出 JSON，列出模块名、Lean 版本、源码校验值及各定理依赖的公理。检查失败时返回非零退出码，并将原因写入标准错误。

## Replay a Lean module

[modules.json](modules.json) lists 24 problem modules and 8 lemma modules with their source hashes and theorem names. A successful run verifies the listed theorems. Use the [Lean evaluator](../../../../lean/README.md) to assess a new submission.

Run the commands above from this directory with a built mathlib 4.8.0 checkout. Put Lean 4.8.0 on your path or pass its executable with `--lean`. Keep the repository layout so `BusinessReformulation` and `ObjectiveUnits` can load [ModelJudge.lean](../../../../lean/lean_equivalence/ModelJudge.lean).

The tool checks SHA-256 hashes, builds the proof in a temporary directory and inspects the axioms used by the registered theorems. Each Lean compilation has a 3600-second timeout. On success it prints JSON with the module name, Lean version, source hash and theorem dependencies. On failure it writes a diagnostic to standard error and exits with a nonzero status.
