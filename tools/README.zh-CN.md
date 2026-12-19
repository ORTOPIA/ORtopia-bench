# 端到端求解评测

[English](README.md) · [建模评测](../lean/README.zh-CN.md) · [题号索引](generators/problem_index.json) · [评测脚本](evaluate_solution.py)

用 Python 3.10 或更高版本，从含有 `tools/` 的根目录运行。P0543 的演示只需要 NumPy 2.x。独立的 Lean 压缩包和旧版分级数据包没有这个求解入口，请使用当前仓库或[评测包](https://github.com/ORTOPIA/ORtopia-bench/releases/download/downloads-e04cd250/ORtopia-Evaluation.zip)。评测包只含一个求解实例。

## 先跑一遍

```bash
python3 -m pip install "numpy>=2,<3"
python3 tools/evaluate_solution.py P0543 small I001 --solver tools/examples/solve_p0543.py --solution answer.json
python3 tools/evaluate_solution.py P0543 small I001 --solution answer.json
```

第一条评测命令把 [P0543 示例程序](examples/solve_p0543.py)和指定实例复制到临时目录，运行求解，把新解写入 `answer.json`，随后调用原题的独立检查器。第二条评测命令只检查已有解。两次的 `passed` 均应为 `true`，复算目标值与公开最优值均为 −2290，`gap` 为 0。两次的 `replayed` 分别为 `true` 和 `false`。每次回放都请在 `optimization_problem_sets/` 之外指定新的解文件路径。

这个小实例由种子生成。示例程序从输入还原数据，枚举各分组的符号组合，用 `witness.negative_group_signs_hex` 记录最优组合。检查器重建矩阵、复算成本并核对最优性。该格式仅适用于这个实例族。

## 提交求解代码与回放验解

1. 从 [problem_index.json](generators/problem_index.json) 定位题目目录。使用 `problem_description/with_symbols/` 下的题面及 `data_instances/<档位>/<实例号>/` 中的全部文件，保留文件名和原始字节。部分实例依赖相邻的 `data.npz`。如使用 Git，请避免自动转换换行符。
2. 提交者须提供可运行的单文件 Python 求解代码，注明题号、档位、实例号和依赖。无需另交解或目标值。若使用 LLM，向它提供题面、数据和本实例的输入输出约定。不要提供参考解、参考求解代码、证明或检查器源码。每题的编码和依赖可能不同，先核对题内说明及 `solver_code/requirements.txt`。小实例的证书格式与大实例的数组模板可能不同。
3. 评测方审阅程序后，在指定实例上重新运行代码。将命令中的 `tools/examples/solve_p0543.py` 换成提交的求解文件。程序通过 `sys.argv[1]` 读取实例 JSON 路径，通过 `sys.argv[2]` 获取要写入的解文件路径。只写到指定的输出路径。回放使用当前 Python 解释器的 `-I -B -X utf8` 模式。可加 `--timeout 120`，分别限制求解和检查进程的运行秒数。
4. 以评测方回放产生的解为准。回放通过须同时满足退出码为 0、`replayed=true`、`passed=true`。省略 `--solver` 只会复核已有解，此时 `replayed=false`。单独验解不能替代回放。

**运行安全**　回放会执行传入的代码。临时目录和 Python 隔离模式无法限制文件与网络访问。请在无凭据的隔离环境中执行，保留只读的输入、参考文件和检查器。不要在宿主机上直接运行未经审阅的代码。

## 读取回执

评测器向标准输出写入单个 JSON 对象，求解日志发往标准错误。需要保存结果时可在命令后加 `> report.json`。

| 字段 | 含义 |
| --- | --- |
| `passed` | `true` 表示检查通过，`false` 表示未通过，`null` 表示未完成判定。退出码依次为 0、1、2。部分题目同时核对证书。 |
| `checker` | 原题 `solver_code/check_feasibility.py` 返回的详细结果。仅使用检查器返回的 `objective` 或 `value` 计分。 |
| `optimum`、`gap` | 读取同题、同档、同实例下的 `optimal_solution.json` 并核对输入指纹。相对差距以小数表示，越小越好。空值不计为零。 |
| `reference_scope` | 参考结果标注的适用范围，例如 `finite_instance` 指给定有限实例。 |

**覆盖范围**　250 题指建模入口。本入口按题号、档位和实例号调用题内检查器。请同时查看 `checker.input_scope`、`checker.category` 及题内回执注明的核验范围。需要其他证书或附件时，运行题内检查器的 `--help` 查看选项。`input_mismatch` 表示输入与登记版本不符，应检查题号、档位、实例号及文件字节。检查器报错时请查看 `reason` 或 `checker.reason`。

## 直接调用题内代码

下面的 Bash 命令用题内参考求解器复现 P0543 的小实例，并显式调用同一个检查器。仅用于验证环境，评测 LLM 时请独立生成求解代码。

```bash
d=$(python3 -c 'import json; print(json.load(open("tools/generators/problem_index.json", encoding="utf-8"))["P0543"])')
python3 -I -B -X utf8 "$d/solver_code/check_feasibility.py" --scale small --case I001 --inspect-input
python3 "$d/solver_code/solver.py" --case I001 --out run
python3 -I -B -X utf8 "$d/solver_code/check_feasibility.py" --instance-file "$d/data_instances/small/I001/instance.json" --solution run/small/I001/solution.json
```

`--inspect-input` 只检查输入身份和数据附件。此时结果应包含 `category=input_checked` 和 `identity_checked=true`，尚未验解。正式验解时，题内检查器应返回 `"passed": true` 和 `"value": -2290`。其他题的求解器参数请查看对应目录。

运行 `python3 tools/test_evaluate_solution.py -v` 可检查求解示例、修改后的错误答案、输入指纹和计分逻辑。
