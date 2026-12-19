# 用 Lean 检查数学模型

[English](README.md) · **简体中文** · [AST 格式](whole/WHOLE_AST.md) · [逐题检查范围](whole/readiness.json)

使用 [evaluate.py](evaluate.py) 检查 LLM 生成的数学模型与参考模型是否等价。Lean 核对优化方向和合法输入域，并检查对任意合法输入，两个模型能否实现相同的业务决策及对应目标值。各题的具体假设见[题目清单](whole/readiness.json)中的 `reference_scope`。

## 配置环境

[下载 Lean 评测包](https://github.com/ORTOPIA/ORtopia-bench/releases/download/lean-250-v2/ORtopia-Lean.zip)或使用当前仓库。在包含 `lean/`、`tools/` 和 `optimization_problem_sets/` 的根目录运行命令。需要 Python 3.10 或更高版本、Lean 4.8.0 和已编译的 mathlib v4.8.0。Windows 用户可使用 WSL，将文件放在 Linux 文件系统中。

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

**3. 生成模型 AST。** 将 `input.json` 的 `statement` 字段交给 LLM，让它根据无符号题面建模。输出抽象语法树（AST）时提供 `coordinates` 和 [AST 格式](whole/WHOLE_AST.md)。不要提供参考模型、证明或示例答案。将输出保存为 `model.json`，只保留单个 UTF-8 JSON 对象，去掉 Markdown 代码围栏，文件上限为 128,000 字节。

| 字段 | 填写内容 |
| --- | --- |
| `version` | 固定为 `"whole-model-1"` |
| `sense` | 优化方向 |
| `accepts` | 合法输入条件 |
| `feasible` | 决策需要满足的全部约束 |
| `value` | 目标函数表达式 |

自定义字段名时，用 `bindings` 对应到公开字段。引入辅助变量时，用 `raw_type` 声明内部决策类型，用 `observe` 说明如何得到公开业务决策。

**4. 运行 Lean 检查。**

```bash
python3 lean/evaluate.py P0543 model.json --out verdict.json
```

如需单独检查格式，可加 `--validate-only`。正式评测时去掉该选项。

## 批量检查

将全部 250 题的输入导出到新目录。

```bash
python3 lean/evaluate.py --export-all inputs --lang zh
```

逐题生成 AST，保存到 `submissions/`，文件名与输入目录中的题号文件相同。题号不连续，请保留原文件名。输入和生成的模型分目录存放。

```bash
python3 lean/evaluate.py --batch submissions --require-all --jobs 4 --out results.json
```

只评部分题目时，去掉 `--require-all`。`--jobs` 指定并行检查的数量，默认值为 1。

## 读取结果

单题查看 `verdict.json` 中的 `whole`。批量检查时，在 `results.json` 的 `results` 数组中逐题查看。

| `whole` | 含义 |
| --- | --- |
| `equivalent` | 已证明等价，计为通过。 |
| `different` | 已证明不等价。 |
| `unknown` | 证明搜索尚未得出结论。 |
| `convention-dependent` | 不同约定下结论不同，查看 `variants`。 |
| `not-graded` | 未评分，查看 `stage` 和 `reason`。 |

批量统计见 `whole_counts` 和 `stage_counts`。`missing` 列出缺交题号，`evaluator_errors` 列出评测出错的题号。排除错误后可单独重跑对应题目。
