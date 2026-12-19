# End-to-end solving

[简体中文](README.zh-CN.md) · [Mathematical modeling](../lean/README.md) · [Problem index](generators/problem_index.json) · [Evaluator](evaluate_solution.py)

Run from the directory containing `tools/` using Python 3.10 or newer. The P0543 demo needs NumPy 2.x. Use the current repository or the [evaluation kit](https://github.com/ORTOPIA/ORtopia-bench/releases/download/downloads-e04cd250/ORtopia-Evaluation.zip). The kit includes one solving instance. Earlier dataset archives and the Lean-only download predate this solver entry point.

## Run the demo

```bash
python3 -m pip install "numpy>=2,<3"
python3 tools/evaluate_solution.py P0543 small I001 --solver tools/examples/solve_p0543.py --solution answer.json
python3 tools/evaluate_solution.py P0543 small I001 --solution answer.json
```

The first evaluation command copies the [P0543 example](examples/solve_p0543.py) and instance into a temporary directory, runs the solver, saves the fresh answer in `answer.json` and calls the problem's checker. The second checks the saved file. Both should report `passed=true`, a verified objective and published optimum of −2290 and `gap=0`. The `replayed` flag is true for the first check and false for the second. For each replay use a new output path outside `optimization_problem_sets/`.

This small instance encodes its data using a seed. The solver reconstructs the data and enumerates sign assignments for the blocks. It encodes its best assignment in `witness.negative_group_signs_hex`. The checker reconstructs the matrix, recomputes cost and verifies optimality. This format is specific to this family of instances.

## Submit and replay solver code

1. Locate the problem using [problem_index.json](generators/problem_index.json). Use the statement in `problem_description/with_symbols/` and every file under `data_instances/<tier>/<case>/`. Preserve file names and original bytes, including any adjacent `data.npz`. Disable automatic line-ending conversion if using Git.
2. Submit runnable solver source in a single Python file and identify the problem, tier, case and dependencies. No separate solution or objective is required. If using an LLM, supply the statement, data and instance-specific input and output conventions. Withhold reference code, reference answers, proofs and checker source. Check the problem documentation and `solver_code/requirements.txt` for dependencies. A small-instance certificate may require a different format from a large-instance array template.
3. We review and replay the submitted program on the designated instance. Replace `tools/examples/solve_p0543.py` with that program. Read the instance JSON at `sys.argv[1]` and write a single JSON answer to the path in `sys.argv[2]`. Replay uses the current interpreter with `-I -B -X utf8`. Optionally add `--timeout 120` to set a 120-second limit for each of the solver and checker processes.
4. We evaluate the solution produced by our replay. A successful replay requires exit code 0, `replayed=true` and `passed=true`. Omitting `--solver` only checks an existing solution and yields `replayed=false`. A saved-answer check alone cannot count as a replay.

**Execution safety**　Replay executes the specified code. A temporary working directory and Python isolated mode provide no filesystem or network sandbox. Use an isolated environment without credentials, with read-only inputs, references and checkers. Never run unreviewed code directly on your host.

## Read the report

The evaluator writes one JSON object to standard output. Solver logs go to standard error. Append `> report.json` to save the report.

| Field | Interpretation |
| --- | --- |
| `passed` | `true` means accepted, `false` means rejected and `null` means no decision. Exit codes are 0, 1 and 2 respectively. Some checkers also verify certificates. |
| `checker` | Full response from the problem's `solver_code/check_feasibility.py`. Scoring uses the checker's `objective` or `value`. |
| `optimum`, `gap` | The evaluator reads `optimal_solution.json` for the same problem, tier and case and checks input fingerprints. Smaller relative gaps are better. Values are fractions. Keep null values distinct from zero. |
| `reference_scope` | The scope recorded with the reference result. For example, `finite_instance` refers to the supplied finite instance. |

**Coverage**　All 250 IDs support mathematical modeling. The wrapper selects the problem checker by ID, tier and case. Inspect `checker.input_scope`, `checker.category` and the scope of the individual check. For additional certificates or attachments, see the problem checker's `--help`. An `input_mismatch` indicates a different input fingerprint. Check the ID, tier, case and file bytes. For errors, inspect `reason` and `checker.reason`.

## Call the problem's scripts directly

These Bash commands use the reference solver on P0543 small/I001 and call the same checker explicitly. Use them for installation tests. Evaluate independently generated code for LLM experiments.

```bash
d=$(python3 -c 'import json; print(json.load(open("tools/generators/problem_index.json", encoding="utf-8"))["P0543"])')
python3 -I -B -X utf8 "$d/solver_code/check_feasibility.py" --scale small --case I001 --inspect-input
python3 "$d/solver_code/solver.py" --case I001 --out run
python3 -I -B -X utf8 "$d/solver_code/check_feasibility.py" --instance-file "$d/data_instances/small/I001/instance.json" --solution run/small/I001/solution.json
```

`--inspect-input` checks only the input identity and attachments. Expect `category=input_checked` and `identity_checked=true` at this stage. The subsequent solution check should report `"passed": true` and `"value": -2290`. Other reference solvers may have different command-line options.

Run `python3 tools/test_evaluate_solution.py -v` to check the demo, a modified answer, input fingerprints and score handling.
