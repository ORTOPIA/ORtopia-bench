# 用 Lean 自动评测数学模型

[English](README.md) · **简体中文** · [逐题评测依据](whole/PROBLEMS.md) · [AST 语法](whole/WHOLE_AST.md)

全部 250 题均可通过 `whole-model-1` 接口自动评测新生成的 JSON 模型。[下载独立评测包](https://github.com/ORTOPIA/ORtopia-bench/releases/download/downloads-e04cd250/ORtopia-Lean.zip)，或使用当前仓库。解压后在同时包含 `lean/`、`tools/` 和 `optimization_problem_sets/` 的目录中运行命令。原来的分级数据包发布较早，未包含这套整模裁判。检查在本地完成，无需 API 密钥。

单题和批量评测都用 [evaluate.py](evaluate.py)。它负责导出输入和检查 JSON，中间的 AST 由你使用的 LLM 生成。[general_terms.py](whole/general_terms.py) 解析模型表达式，[general_kernel.py](whole/general_kernel.py) 调用 Lean 核验证明。[ModelJudge.lean](lean_equivalence/ModelJudge.lean) 定义 Lean 要证明的等价关系。输入为数学模型 AST，无需提交求解程序或数值解。

## 一、检查环境

使用 Python 3.10 或更高版本，评测脚本只依赖 Python 标准库。可以先不安装 Lean，运行以下命令查看支持的题号并检查示例格式。

```bash
python3 lean/evaluate.py --list
python3 lean/evaluate.py P0450 lean/whole/examples/P0450.json --validate-only
```

第一条命令列出 250 个题号，第二条应返回 `"stage": "valid-syntax"`。这一步只检查格式。

正式评测使用 Lean **4.8.0** 和已编译的 **mathlib v4.8.0**。下面的 Bash 命令假定已安装 [elan](https://github.com/leanprover/elan) 和 Git。Windows 用户可在 WSL 的 Linux 文件系统中操作。

```bash
export ELAN_TOOLCHAIN=leanprover/lean4:v4.8.0
elan toolchain install "$ELAN_TOOLCHAIN"
export LEAN_BIN="$(elan which lean)"
"$LEAN_BIN" --version
git clone --branch v4.8.0 --depth 1 https://github.com/leanprover-community/mathlib4.git mathlib4
(cd mathlib4 && lake exe cache get)
export RCO_MATHLIB_ROOT="$PWD/mathlib4"
```

已有环境时，将 `LEAN_BIN` 指向 Lean 4.8.0 可执行文件的绝对路径，将 `RCO_MATHLIB_ROOT` 指向含有 `lean-toolchain` 和 `.lake/build/lib` 的 mathlib 根目录。新开终端后需重新设置环境变量。

用仓库里的完整模型验证环境。

```bash
python3 lean/evaluate.py P0450 lean/whole/examples/P0450.json --out verdict.json
python3 -c 'import json; print(json.load(open("verdict.json", encoding="utf-8"))["whole"])'
python3 lean/evaluate.py P0543 lean/whole/examples/P0543.json
python3 lean/test_evaluate.py -v
```

第二条应输出 `equivalent`。第三条检查[秩至多为一的整数半正定模型 P0543](whole/examples/P0543.json)，回执应包含 `"whole": "equivalent"`。配置好 Lean 后，自测还会把优化方向反转，确认判定变成 `different`，并核对 250 题的中英文题面及公开接口。

### 验证 Lean 能否识别错误模型

保留 P0543 的全部约束和目标表达式，只把最小化改成最大化。第二条命令应返回 `"stage": "lean"` 和 `"whole": "different"`。

```bash
python3 -c 'import json; p=json.load(open("lean/whole/examples/P0543.json",encoding="utf-8")); p["sense"]="max"; print(json.dumps(p))' > wrong.json
python3 lean/evaluate.py P0543 wrong.json
```

## 二、评测自己的模型

1. 从 `--list` 中选择题号。导出该题的无符号题面和公开字段定义。英文题面使用 `--lang en`。
2. 将 `statement` 中的自然语言题面交给 LLM 建模。输出 AST 时，提供 `coordinates` 中的公开字段、类型及 [AST 语法](whole/WHOLE_AST.md)。不要提供参考模型、证明、检查器代码或已解示例。实验报告应记录题面语言及实际提供的字段。
3. 将 LLM 输出保存成单个 UTF-8 JSON 对象，最多 128,000 字节，去掉 Markdown 代码围栏。用相同题号运行检查。

```bash
python3 lean/evaluate.py P0450 --input --lang zh --out input.json
# 将 LLM 生成的 AST 保存为 model.json
python3 lean/evaluate.py P0450 model.json --validate-only
python3 lean/evaluate.py P0450 model.json --out verdict.json
```

可以使用下面这段输出要求。

> 按公开字段生成一个 `whole-model-1` JSON 对象。将 `version` 设为 `whole-model-1`，用 `sense` 指定优化方向，用 `accepts` 表示合法输入条件，用 `feasible` 表示全部约束，用 `value` 表示目标函数。若采用自己的字段名，用 `bindings` 对应到公开字段。若引入辅助变量，用 `raw_type` 和 `observe` 说明内部决策及其到公开业务决策的映射。只输出 JSON。

[完整 AST 文件](whole/examples/P0450.json)可用于调试。也可以按 `formulas` 数组提供输入条件、约束和一个目标函数。

## 三、批量检查和阅读结果

完整评测时，先将 250 道题的输入导出到新目录。题号不连续，请保留导出文件的题号。每份输入只包含题号、语言、无符号题面、格式版本和公开字段。用 LLM 逐题生成 AST，并将结果按 `submissions/Pxxxx.json` 保存。将输入和模型分开存放。

```bash
python3 lean/evaluate.py --export-all inputs --lang zh
# 在 submissions/ 中准备 250 份模型
python3 lean/evaluate.py --batch submissions --require-all --jobs 4 --out results.json
```

`--require-all` 在启动 Lean 前检查是否缺交，`--jobs` 控制并发数，默认值为 1。内存有限时可以减小并发数。

只评部分题目时，将每份模型文件按题号命名，如 `P0007.json`、`P0450.json`，放入 `submissions/`。结果文件放在该目录外。

```bash
python3 lean/evaluate.py --batch submissions --out results.json
```

程序读取目录中符合 `Pxxxx.json` 命名的文件，输出 `whole_counts`、`stage_counts`、评测故障题号 `evaluator_errors` 及逐题回执。遇到未接入的题号会在运行前提示。`missing` 列出相对 250 题目录缺交的题号。缺交题目不计入上述回执统计。

| 回执中的 `whole` | 含义 |
| --- | --- |
| `equivalent` | 已证等价。优化方向、合法输入域一致，并且任意合法输入下，两边都能保留对方的可行业务决策和目标值。 |
| `different` | 已证不等价。 |
| `unknown` | 证明搜索未得到结论。 |
| `convention-dependent` | P0462 的两种业务约定得到不同结论，分别查看 `variants`。 |
| `not-graded` | 查看 `stage` 和 `reason`，可能只做了格式检查、字段尚未对应或缺少依赖。 |

仅将 `whole` 为 `equivalent` 的模型计为已验证通过。未判定和已证不等价分别统计。查看 `stage` 确认判定依据。退出码 0 表示命令执行完毕，退出码 2 表示调用或评测环境异常。依赖缺失、参考文件缺失及超时等问题应排除后再计分。

主验证流程可用 `RCO_LEAN_TIMEOUT_SECONDS` 限制每个 Lean 子进程的秒数，默认不限时。多次运行时，可设置 `RCO_WHOLE_CORE_CACHE` 指向评测器专用的本地缓存目录。

## 四、证明覆盖的范围

在[逐题登记表](whole/readiness.json)中查看 `reference_scope`，也可以运行 `python3 lean/evaluation/meaning_pilot/judge.py P0502 --contract` 查看单题约定。新增的 P0500–P0543 共 44 题逐题说明了共享的数学原语和数据。概率律、积分或状态转移等可作为双方共用的输入。Lean 在给定输入和公开业务决策的范围内证明等价，不另行从原论文推导这些共享原语。

| 题号 | 检查范围 |
| --- | --- |
| P0502 | 给定观测状态和续值，比较单期调派、可用标志、状态转移和一步 Bellman 成本。双方共用期内插值和退班计费时点约定，检查不覆盖无限期未折现总和或四小时仿真。 |
| P0520 | 检查式 (12)–(14) 的主问题。可用列、各列的扩建请求及最优运营成本为已知数据，不重新生成列或求解运营子问题。 |
| P0462 | 分别检查连续交付（`divisible`）与整单位交付（`wholeUnits`）。两种约定结论不同或有一项未决时，查看 `variants` 的分项回执。 |

## 五、回归测试

用以下命令对新增的 44 题逐题运行三组对照。

```bash
python3 lean/whole/replay_extensions.py --jobs 4 --out extensions.json
```

共 132 个用例，均由参考定义生成。每题的参考 AST 和增加一个 `Unit` 辅助变量、再通过 `observe` 投影回公开决策的 AST 都应得到 `equivalent`。反转优化方向后应得到 `different`。这些用例用于验证评测器，需与 LLM 独立生成模型的评测结果分开统计。

## 六、其他入口与历史回放

| 范围 | 使用方法 |
| --- | --- |
| 已登记的 250 题整模检查 | 使用 `lean/evaluate.py`。也可以运行 `python3 lean/evaluation/meaning_pilot/serve.py --port 8765` 启动[本地 HTTP 接口](evaluation/meaning_pilot/README.md)。 |
| 226 题逐式检查，含 P0500–P0519 | `python3 lean/check.py --list` 列出检查的具体公式。检查候选公式时加 `--problem ID --candidate Candidate.lean`。 |
| P0500–P0519 | `python3 lean/check.py --problem P0500` 回放已登记的重构证明。新 Lean 模型需通过 `--model-candidate FILE` 提供模型和证书。 |
| P0520–P0543 | `python3 tools/external_checkers/formulation/modeling_replay/replay.py P0520 --lean "$LEAN_BIN" --mathlib "$RCO_MATHLIB_ROOT"` 回放登记的证明。 |

上述 20 题和 24 题的历史证明回放继续保留。评测这两组题的新 JSON 模型时，统一使用 `lean/evaluate.py`。[五项历史补充核验](../tools/external_checkers/formulation/frozen_supplements/README.md)还需要匹配原始输入。已登记证明的回放结果仅适用于对应模型。

如需全量复查，可运行 `python3 lean/whole/basis.py --all --jobs 2` 编译所有整模参考，再运行 `python3 lean/whole/replay_interfaces.py --jobs 2 --out controls.json`，检查 250 个接口能否识别反转优化方向的对照模型。全量复查耗时较长。
