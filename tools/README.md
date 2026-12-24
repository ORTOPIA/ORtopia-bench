# End-to-end solving

[简体中文](README.zh-CN.md) · [Problem index](generators/problem_index.json) · [Evaluator](evaluate_solution.py)

This example uses problem `P0543`, tier `small`, case `I001`. You complete steps 1–3. We handle step 4.

## 1. Prepare the three inputs for the LLM

Run this command from the repository root. If you use a download package, first save [prepare.py](https://raw.githubusercontent.com/ORTOPIA/ORtopia-bench/main/prepare.py) in the extracted directory containing `tools/` and `optimization_problem_sets/`.

```bash
python prepare.py P0543 small I001
```

**Purpose**　Collect the symbolic problem statement, all data for the selected instance and the JSON solution template.

**Inputs**　[Problem ID](generators/problem_index.json) `P0543`, tier `small` and instance ID `I001`. The statement is in English by default. Add `--lang zh` for Chinese.

**Output**　This example creates three files in `inputs/`. Give the LLM every file listed by the command.

- `problem.md` contains the symbolic statement.
- `instance.json` contains the instance data. The script also copies any other files in the selected instance directory, preserving subdirectories.
- `solution_template.json` specifies the fields and encoding of the solution.

The script looks up the problem ID, reads the statement from `problem_description/with_symbols/` and copies every file in `data_instances/small/I001/`. For another instance, use its directory name. Check the paths printed by the command. If `inputs/` already contains different files, the script uses a separate directory named after the problem, tier, instance and language. You can also choose a new directory with `--out`.

This example uses the `witness` format. If another template requires `instance_sha256`, compute it from the original bytes of the selected `instance.json` when submitting the solution.

<details>
<summary>Solution format template and input details for P0543 small I001</summary>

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

The solver replaces all three `null` entries with the computed optimum and the empty string with the hexadecimal encoding described below.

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

For a rank-one factorization $X=vv^\top$, encode the first component of $v$ in each block as 1 if negative and 0 otherwise, in block order. Store `np.packbits(bits, bitorder="big").tobytes().hex()` in `witness.negative_group_signs_hex`.

</details>

## 2. Design your own prompts and workflow

You decide how to use the LLM to develop the solver. You can generate the entire program in one pass or use several rounds to analyze the problem, design an algorithm, write code and debug it.

## 3. Submit the solver code

Submit the final solver as one Python file, `my_solver.py`. Include `P0543`, `small`, `I001` and the required dependencies. You do not need to submit prompts, chat transcripts or a solution file.

**Solver interface for replay**

- `sys.argv[1]` gives the path to the instance JSON file. The solver reads its input from this file.
- `sys.argv[2]` gives the output path. The solver writes its solution there in the JSON format required for the instance.

## 4. We replay and evaluate your code

We install the required dependencies in an isolated environment and run this command from the repository root.

```bash
python tools/evaluate_solution.py P0543 small I001 --solver my_solver.py --solution answer.json
```

The evaluator runs the submitted code, saves the generated solution to `answer.json` and calls the problem’s checker to verify feasibility and recompute the objective. It then calculates the relative gap (Gap). For an instance registered with a reference value, `reference_passed` is true when the feasible objective equals or improves on that reference in the problem’s objective direction. This status records performance against the reference and does not establish a global-optimality proof.

## Try the example locally (optional)

[Download the evaluation kit](https://github.com/ORTOPIA/ORtopia-bench/releases/download/downloads-e04cd250/ORtopia-Evaluation.zip) and unzip it. Run the [example solver](examples/solve_p0543.py) from `ORtopia-Evaluation/` using Python 3.10 or newer. Use a new output filename for each run.

```bash
python -m pip install "numpy>=2,<3"
python tools/evaluate_solution.py P0543 small I001 --solver tools/examples/solve_p0543.py --solution example.json
```
