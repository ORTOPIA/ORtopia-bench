# 端到端求解评测

[English](README.md) · [题号索引](generators/problem_index.json) · [评测脚本](evaluate_solution.py)

以下以 `P0543` 的小规模实例 `I001` 为例。你负责前 3 步，我们负责第 4 步。

## 1. 给 LLM 提供材料

把[题面](../optimization_problem_sets/12_general_optimization_network_modeling/Integer-Semidefinite-Optimization-With-Rank-At-Most-One_OR%28UTD-24%29_2022/problem_description/with_symbols/problem_statement_symbolic_CN.md)和[实例数据](../optimization_problem_sets/12_general_optimization_network_modeling/Integer-Semidefinite-Optimization-With-Rank-At-Most-One_OR%28UTD-24%29_2022/data_instances/small/I001/instance.json)发给 LLM。这个实例用种子表示数据，请把下方的还原规则和解格式一起发给 LLM。换用其他实例时，提供对应的规则和全部数据附件。

<details>
<summary>复制给 LLM 的输入输出要求（仅适用于 P0543 small I001）</summary>

按下列顺序读取实例并还原数据。

```python
import json, sys
from pathlib import Path
import numpy as np

x = json.loads(Path(sys.argv[1]).read_bytes())
g, w, offset = x["groups"], x["block"], x["offset"]
r = np.random.Generator(np.random.PCG64(x["seed"]))
m = r.integers(1, 5 + offset % 5, (g, w), dtype=np.int64)
e = 2 * r.integers(0, 2, (g, w - 1), dtype=np.int64) - 1
c = r.integers(1, 50 + offset, g, dtype=np.int64)
c *= 2 * r.integers(0, 2, g, dtype=np.int64) - 1
d = r.integers(-4, 6, (g, w), dtype=np.int64)
```

矩阵的行列索引按组排列，每组有 `w` 个位置。对角元为 `m**2`，组内相邻位置的矩阵元素为 `e * m[:, :-1] * m[:, 1:]`。目标是最小化对角元与 `d` 的加权和，加上各组末位与下一组首位之间的矩阵元素与 `c` 的加权和。最后一组接回第一组。

输出 JSON 中，`sense` 为 `"min"`，`claim` 为 `"original_optimal"`，`value`、`lower_bound` 和 `upper_bound` 均填求得的最优值。对秩一分解 $X=vv^\top$，按组取 $v$ 的每组首项，负数记 1，否则记 0。用 `np.packbits(bits, bitorder="big").tobytes().hex()` 编码后写入 `witness.negative_group_signs_hex`。

</details>

## 2. 让 LLM 生成求解程序

> 请写一个单文件 Python 求解程序。从 `sys.argv[1]` 指定的路径读取实例 JSON，按给定规则还原数据并求解。把解按约定格式写入 `sys.argv[2]` 指定的 JSON 文件。请只返回完整源码。

## 3. 提交源码

将生成的代码保存为 `my_solver.py`，提交这个文件并注明 `P0543`、`small`、`I001` 和程序所需的依赖。无需自行生成或提交 `answer.json`。

## 4. 我们回放并评测

我们在隔离环境中安装程序所需的依赖，从仓库根目录执行以下命令。

```bash
python tools/evaluate_solution.py P0543 small I001 --solver my_solver.py --solution answer.json
```

评测脚本运行提交的代码，将新生成的解保存到 `answer.json`，再调用题内检查器验证可行性并复算目标值。若有可比的已知最优值，脚本还会计算相对差距（Gap）。

## 本地试跑示例（可选）

[下载评测包](https://github.com/ORTOPIA/ORtopia-bench/releases/download/downloads-e04cd250/ORtopia-Evaluation.zip)，解压后在 `ORtopia-Evaluation/` 目录下用 Python 3.10 或更高版本运行[示例求解器](examples/solve_p0543.py)。每次试跑请使用新的输出文件名。

```bash
python -m pip install "numpy>=2,<3"
python tools/evaluate_solution.py P0543 small I001 --solver tools/examples/solve_p0543.py --solution example.json
```
