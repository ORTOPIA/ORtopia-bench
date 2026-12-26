# 用 Lean 检查数学模型

[English](README.md) · **简体中文** · [AST 格式](whole/WHOLE_AST.md) · [逐题检查范围](whole/readiness.json)

给原稿计分前，请先查看[如何区分接口差异、有效反例与转写偏差](R32.md)。

新增的反例搜索、实数域证明和分规则判定见[通用接口中的证明和反例搜索](R31.md)。

扩展参考模型、可编辑示例和 250 题混合接口的用法见 [R20 指南](EXTENDED.zh-CN.md)。

使用 [evaluate.py](evaluate.py) 检查数学模型是否为参考模型的有效重构。从[逐题索引](whole/PROBLEMS.md)打开对应的 `WholeBasis.lean`，即可查看基于 [`PlanGraph.Equivalent`](whole/PlanGraph.lean) 的 `criterion`。

R30 通用版的有效重构结果见 `business_status` 和批量的 `business_counts`。请先阅读[判定范围与运行说明](R30.md)。

原有严格判据 `whole` 要求两个模型的优化方向一致。对满足参考模型数学条件的每个输入，从任一模型选取一个可行解，都能在另一模型中找到公开方案和目标值完全相同的可行解。这个要求包括非最优方案。两个模型可以使用不同的辅助变量，无需逐条对齐公式或证明输入域一致。各题的具体假设见[题目清单](whole/readiness.json)中的 `reference_scope`。

默认接口覆盖 250 题。使用 `python3 lean/evaluate.py --capabilities` 查询每题可尝试的证明方法。40 题支持用 `--interface r20` 显式选择另一套参考定义，参见 [P0473 示例](unified/examples/r20/README.md)。`--audit-library` 用于复编固定命题，不能给提交判分。

R30 默认检查 250 个题号，均可使用 `whole-model-1`。每份提交限时 3,600 秒，各种搜索方法共用这段时间。运行以下命令可核对每个接口是否通过正反对照。

```bash
python3 lean/evaluate.py --verify-routes --jobs 16 --out controls.json
python3 lean/evaluate.py P0462 --verify-routes
```

每个规则都要证明增加辅助目标变量后等价，并证明反向优化的测试稿在严格判据下不同。P0462 同时测试两种规则。69 题另有独立检查，给原约束加入恒真的合取项，并单独调用从固定证明提取的策略。该命令只生成自检回执。评估用户模型请使用下文的单题或批量命令。

R30 将 183 组早期证明逐项对应至现行的 69 道题。14 组按现行模型重写。169 组独立引理在隔离命名空间重编，提取可以直接应用的结论并验证参数替换。使用 `python3 lean/evaluate.py --verify-adaptations --jobs 16 --out adapted.json` 重做专项自检。原有的固定算例仍然只在其证明覆盖的范围内成立。未知状态不会用旧成绩填补。详情见[使用说明](R30.md)。

## 配置环境

请使用当前整合包中的文件。在包含 `lean/`、`tools/` 和 `optimization_problem_sets/` 的根目录运行命令。需要 Python 3.10 或更高版本、Lean 4.8.0 和已编译的 mathlib v4.8.0。Windows 用户可使用 WSL，将文件放在 Linux 文件系统中。

已有环境时，将 `LEAN_BIN` 设为 Lean 可执行文件的绝对路径，将 `RCO_MATHLIB_ROOT` 设为包含 `lean-toolchain` 和 `.lake/build/lib` 的 mathlib 根目录。首次安装时，先安装 [elan](https://github.com/leanprover/elan) 和 Git，再运行以下 Bash 命令。

```bash
export ELAN_TOOLCHAIN=leanprover/lean4:v4.8.0
elan toolchain install "$ELAN_TOOLCHAIN"
export LEAN_BIN="$(elan which lean)"
"$LEAN_BIN" --version
git clone --branch v4.8.0 --depth 1 https://github.com/leanprover-community/mathlib4.git mathlib4
(cd mathlib4 && lake exe cache get)
export RCO_MATHLIB_ROOT="$PWD/mathlib4"
```

新开终端后需重新设置环境变量。

## 检查单个模型

**1. 选择题号。** 运行以下命令查看可用题号。导出和检查时使用同一题号。

```bash
python3 lean/evaluate.py --list
```

**2. 导出输入。** 将 `P0543` 替换为所选题号。英文题面使用 `--lang en`。

```bash
python3 lean/evaluate.py P0543 --input --lang zh --out input.json
```

**3. 独立建模，再编码。** 只向 LLM 提供 `input.json` 中的 `statement`，让它自定义符号并用中文说明业务含义。先保存建模结果，再运行下面的命令获取字段含义和类型。编码时保持数学模型不变。

```bash
python3 lean/evaluate.py P0543 --schema --out schema.json
```

按 [AST 格式](whole/WHOLE_AST.md)生成 `model.json`，保存为单个 UTF-8 JSON 对象，最多 128,000 字节。无论题面语言如何，以下说明都用中文填写。

| 必填字段 | 填写内容 |
| --- | --- |
| `version`、`sense` | `"whole-model-1"` 和优化方向 |
| `roots` | `raw` 描述整个决策，直接使用的输入或元组分量也要注明含义 |
| `axes` | 每个集合索引和局部变量的含义，无局部量时填 `{}` |
| `bindings` | 每个本地字段名对应一个含 `meaning` 的对象。按 `schema.json` 的 `fields` 选择匹配的中文含义，无字段时填 `{}` |
| `formulas` | 为约束和唯一的目标函数填写 `kind`、中文 `meaning` 与 `expr`。可另列输入条件 |

**4. 运行 Lean 检查。**

```bash
python3 lean/evaluate.py P0543 model.json --out verdict.json
```

加 `--validate-only` 可先检查格式和字段映射。若 `stage` 为 `invalid-submission`，按 `reason` 补齐或修正内容。若为 `mapping-unresolved`，检查 `submission_feedback` 指出的字段，按字段表澄清中文含义。去掉该选项后，评测器自动生成 Lean 代码并检查整模等价性。

## 批量检查

将全部 250 题的输入导出到新目录。

```bash
python3 lean/evaluate.py --export-all inputs --lang zh
```

完成独立建模后，将各题的字段表导出到另一目录。

```bash
python3 lean/evaluate.py --export-schemas schemas
```

按相同题号配对字段表与模型，逐题生成带中文含义的 AST，保存到 `submissions/`，文件名与输入目录中的题号文件相同。题号不连续，请保留原文件名。输入和生成的模型分目录存放。

```bash
python3 lean/evaluate.py --batch submissions --require-all --jobs 4 --out results.json
```

只评部分题目时，去掉 `--require-all`。`--jobs` 指定并行检查的数量，默认值为 1。

## 读取结果

每份模型的验证时限为 3600 秒。批量检查时，各份模型独立计时。单题查看 `verdict.json` 的 `whole`，批量查看 `results.json` 的 `results` 数组。

| `whole` | 含义 |
| --- | --- |
| `equivalent` | 已证明等价，计为通过。 |
| `different` | 公开接口下不满足严格判据。是否有有效重构另看 `business_status`。 |
| `unknown` | 证明搜索尚未得出结论。 |
| `convention-dependent` | 不同约定下结论不同，查看 `variants`。 |
| `not-graded` | 未评分，查看 `stage` 和 `reason`。超时对应 `referee-timeout`。 |

批量统计见 `whole_counts` 和 `stage_counts`。`missing` 列出缺交题号，`evaluator_errors` 列出评测出错的题号。排除错误后可单独重跑对应题目。
