# 用 Lean 检查数学模型

[English](README.md) · **简体中文** · [AST 格式](whole/WHOLE_AST.md) · [逐题检查范围](whole/readiness.json)

使用 [evaluate.py](evaluate.py) 检查数学模型是否为参考模型的有效重构。从[逐题索引](whole/PROBLEMS.md)打开对应的 `WholeBasis.lean`，即可查看基于 [`PlanGraph.Equivalent`](whole/PlanGraph.lean) 的 `criterion`。

两个模型的优化方向必须一致。对满足参考模型数学条件的每个输入，从任一模型选取一个可行解，都能在另一模型中找到公开方案和目标值完全相同的可行解。这个要求包括非最优方案。两个模型可以使用不同的辅助变量，无需逐条对齐公式或证明输入域一致。各题的具体假设见[题目清单](whole/readiness.json)中的 `reference_scope`。

## 配置环境

[下载 Lean 评测包](https://github.com/ORTOPIA/ORtopia-bench/releases/download/lean-250-v4.1/ORtopia-Lean.zip)或使用当前仓库。在包含 `lean/`、`tools/` 和 `optimization_problem_sets/` 的根目录运行命令。需要 Python 3.10 或更高版本、Lean 4.8.0 和已编译的 mathlib v4.8.0。Windows 用户可使用 WSL，将文件放在 Linux 文件系统中。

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
| `different` | 已证明不等价。 |
| `unknown` | 证明搜索尚未得出结论。 |
| `convention-dependent` | 不同约定下结论不同，查看 `variants`。 |
| `not-graded` | 未评分，查看 `stage` 和 `reason`。超时对应 `referee-timeout`。 |

批量统计见 `whole_counts` 和 `stage_counts`。`missing` 列出缺交题号，`evaluator_errors` 列出评测出错的题号。排除错误后可单独重跑对应题目。
