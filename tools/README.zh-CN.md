# 端到端求解评测

[English](README.md) · [题号索引](generators/problem_index.json) · [示例求解器](examples/solve_p0543.py)

## 运行示例

[下载评测包](https://github.com/ORTOPIA/ORtopia-bench/releases/download/downloads-e04cd250/ORtopia-Evaluation.zip)，解压后在 `ORtopia-Evaluation/` 目录打开终端。使用 Python 3.10 或更高版本。如果系统使用 `python3`，将下方的 `python` 换成 `python3`。

```bash
python -m pip install "numpy>=2,<3"
python tools/evaluate_solution.py P0543 small I001 --solver tools/examples/solve_p0543.py --solution example.json
```

这条评测命令会运行求解器，将解保存到 `example.json`，再自动调用题内检查器验解并复算目标值。

## 提交自己的求解代码

1. 评测包提供 `P0543 small I001`。换题时请使用完整仓库，按[题号索引](generators/problem_index.json)找到对应目录。向 LLM 提供 `problem_description/with_symbols/` 下的题面、`data_instances/<档位>/<实例号>/` 下的全部输入和该题的解格式。
2. 让 LLM 编写单文件程序 `my_solver.py`，从 `sys.argv[1]` 指定的路径读取实例 JSON。若有 `data.npz`，从输入文件所在目录读取。按题目要求把解写入 `sys.argv[2]` 指定的 JSON 文件。
3. 将程序放在根目录，安装所需依赖。替换下方的题号、档位和实例号，运行命令。输出文件路径须位于 `optimization_problem_sets/` 之外，每次使用新文件名。

```bash
python tools/evaluate_solution.py P0543 small I001 --solver my_solver.py --solution answer.json
```

提交 `my_solver.py` 并注明题号、档位、实例号和依赖。我们用上述命令回放提交的代码，以回放生成的解为准。

回放会执行传入的代码。运行他人程序前请先审阅源码，并使用无凭据、限制文件和网络访问的隔离环境。
