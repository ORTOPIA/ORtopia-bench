# 端到端求解评测

[English](README.md) · [题号索引](generators/problem_index.json) · [评测脚本](evaluate_solution.py)

以下以 `P0543` 的小规模实例 `I001` 为例。你负责前 3 步，我们负责第 4 步。

## 1. 准备发给大模型的三份材料

在仓库根目录运行以下命令。使用分级下载包时，先将 [prepare.py](https://raw.githubusercontent.com/ORTOPIA/ORtopia-bench/main/prepare.py) 保存到解压后含 `tools/` 和 `optimization_problem_sets/` 的目录。

```bash
python prepare.py P0543 small I001
```

**目的**　一次取出带符号的题面、所选实例的全部数据和解的 JSON 格式模板。

**输入**　[题号](generators/problem_index.json) `P0543`、规模 `small`、实例号 `I001`。默认使用英文题面，中文版加 `--lang zh`。

**输出**　本例在 `inputs/` 下生成以下三个文件。将命令列出的全部文件一起发给大模型。

- `problem.md` 是带符号的题面。
- `instance.json` 是实例数据。若该实例还有其他文件，脚本会一并复制并保留子目录。
- `solution_template.json` 规定解的字段和编码方式。

脚本按题号索引定位题目，从 `problem_description/with_symbols/` 读取题面，复制 `data_instances/small/I001/` 中的所有文件。其他实例请使用对应目录名。查看终端打印的实际路径。若 `inputs/` 已有不同内容，脚本会另存到按题号、规模、实例号和语言命名的目录，也可以用 `--out` 指定新目录。

本例使用 `witness` 格式。若其他题目的模板要求填写 `instance_sha256`，提交时应按所选 `instance.json` 的原始字节计算该值。

<details>
<summary>P0543 small I001 的输出格式模板和数据说明</summary>

```json
{
  "sense": "min",
  "claim": "original_optimal",
  "value": null,
  "lower_bound": null,
  "upper_bound": null,
  "witness": {"negative_group_signs_hex": ""}
}
```

求解程序将三个 `null` 替换为求得的最优值，将空字符串替换为下文说明的十六进制编码。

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

对秩一分解 $X=vv^\top$，按组取 $v$ 的每组首项，负数记 1，否则记 0。用 `np.packbits(bits, bitorder="big").tobytes().hex()` 编码后写入 `witness.negative_group_signs_hex`。

</details>

## 2. 自行设计提示词和求解流程

由你决定如何使用 LLM 编写求解代码。你可以让 LLM 一次生成完整程序，也可以分多轮完成问题分析、算法设计、代码生成和调试。

## 3. 提交求解代码

将最终的求解程序保存为单个 Python 文件 `my_solver.py`，提交时注明 `P0543`、`small`、`I001` 和所需依赖。无需提交提示词、对话记录或解文件。

**程序的回放接口**

- `sys.argv[1]` 是实例 JSON 的路径，程序从这里读取输入。
- `sys.argv[2]` 是输出文件的路径，程序将求得的解按该实例要求的 JSON 格式写入这里。

## 4. 我们回放并评测

我们在隔离环境中安装程序所需的依赖，从仓库根目录执行以下命令。

```bash
python tools/evaluate_solution.py P0543 small I001 --solver my_solver.py --solution answer.json
```

评测脚本运行提交的代码，将新生成的解保存到 `answer.json`，调用题内检查器验证可行性并复算目标值，最后计算相对差距（Gap）。实例登记为参考值时，只有可行解的目标值等于或优于参考值，`reference_passed` 才为 `true`。这个字段表示相对参考值的达标情况，不表示已经证明全局最优。

## 本地试跑示例（可选）

[下载评测包](https://github.com/ORTOPIA/ORtopia-bench/releases/download/downloads-e04cd250/ORtopia-Evaluation.zip)，解压后在 `ORtopia-Evaluation/` 目录下用 Python 3.10 或更高版本运行[示例求解器](examples/solve_p0543.py)。每次试跑请使用新的输出文件名。

```bash
python -m pip install "numpy>=2,<3"
python tools/evaluate_solution.py P0543 small I001 --solver tools/examples/solve_p0543.py --solution example.json
```
