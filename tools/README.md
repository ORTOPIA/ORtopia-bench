# End-to-end solving

[简体中文](README.zh-CN.md) · [Problem index](generators/problem_index.json) · [Evaluator](evaluate_solution.py)

This example uses problem `P0543`, tier `small`, case `I001`. You complete steps 1–3. We handle step 4.

## 1. Give the LLM the materials

Give the LLM the [problem statement](../optimization_problem_sets/12_general_optimization_network_modeling/Integer-Semidefinite-Optimization-With-Rank-At-Most-One_OR%28UTD-24%29_2022/problem_description/with_symbols/problem_statement_symbolic.md) and [instance data](../optimization_problem_sets/12_general_optimization_network_modeling/Integer-Semidefinite-Optimization-With-Rank-At-Most-One_OR%28UTD-24%29_2022/data_instances/small/I001/instance.json). This instance uses a seed. Include the reconstruction rules and output format below. For other instances, use their own rules and include all data attachments.

<details>
<summary>Input and output instructions to copy into the prompt for P0543 small I001 only</summary>

Read the instance and reconstruct the data in this order.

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

The matrix indices are grouped into blocks of `w` positions. Its diagonal entries are `m**2`. The entries between adjacent positions within each block are `e * m[:, :-1] * m[:, 1:]`. Minimize the sum of the diagonal entries weighted by `d` plus the entries linking the last position of each block to the first of the next, weighted by `c`. The last block wraps to the first.

In the output JSON, set `sense` to `"min"`, `claim` to `"original_optimal"` and `value`, `lower_bound` and `upper_bound` to the computed optimum. For a rank-one factorization $X=vv^\top$, encode the first component of $v$ in each block as 1 if negative and 0 otherwise, in block order. Store `np.packbits(bits, bitorder="big").tobytes().hex()` in `witness.negative_group_signs_hex`.

</details>

## 2. Ask the LLM to generate the solver

> Write a single-file Python solver. Read the instance JSON from the path in `sys.argv[1]`, reconstruct the data using the supplied rules and solve the problem. Write the solution in the required JSON format to the path in `sys.argv[2]`. Return only the complete source code.

## 3. Submit the source code

Save the generated code as `my_solver.py` and submit that file. Include `P0543`, `small`, `I001` and the dependencies your solver needs. You do not need to generate or submit `answer.json`.

## 4. We replay and evaluate your code

We install the required dependencies in an isolated environment and run this command from the repository root.

```bash
python tools/evaluate_solution.py P0543 small I001 --solver my_solver.py --solution answer.json
```

The evaluator runs the submitted code, saves the generated solution to `answer.json` and calls the problem’s checker to verify feasibility and recompute the objective. When a comparable optimum is available, it also calculates the relative gap.

## Try the example locally (optional)

[Download the evaluation kit](https://github.com/ORTOPIA/ORtopia-bench/releases/download/downloads-e04cd250/ORtopia-Evaluation.zip) and unzip it. Run the [example solver](examples/solve_p0543.py) from `ORtopia-Evaluation/` using Python 3.10 or newer. Use a new output filename for each run.

```bash
python -m pip install "numpy>=2,<3"
python tools/evaluate_solution.py P0543 small I001 --solver tools/examples/solve_p0543.py --solution example.json
```
