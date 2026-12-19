# End-to-end solving

[简体中文](README.zh-CN.md) · [Problem index](generators/problem_index.json) · [Example solver](examples/solve_p0543.py)

## Run the example

[Download the evaluation kit](https://github.com/ORTOPIA/ORtopia-bench/releases/download/downloads-e04cd250/ORtopia-Evaluation.zip), unzip it and open a terminal in `ORtopia-Evaluation/`. Use Python 3.10 or newer. If your system uses `python3`, replace `python` with `python3` in the commands below.

```bash
python -m pip install "numpy>=2,<3"
python tools/evaluate_solution.py P0543 small I001 --solver tools/examples/solve_p0543.py --solution example.json
```

The evaluation command runs the solver, saves its solution to `example.json` and calls the problem’s checker to verify the solution and recompute the objective.

## Submit your own solver

1. The kit includes `P0543 small I001`. For other problems, use the full repository and locate the problem in the [index](generators/problem_index.json). Give the LLM the statement from `problem_description/with_symbols/`, all inputs in `data_instances/<tier>/<case>/` and the required solution format.
2. Ask the LLM to write a single file, `my_solver.py`. Read the instance JSON from the path in `sys.argv[1]` and any `data.npz` from the same directory. Write the solution in the required JSON format to the path in `sys.argv[2]`.
3. Put the solver in the root directory and install its dependencies. Replace the problem ID, tier and case in the command below. Use a new output filename outside `optimization_problem_sets/` for each run.

```bash
python tools/evaluate_solution.py P0543 small I001 --solver my_solver.py --solution answer.json
```

Submit `my_solver.py` with the problem ID, tier, case and dependencies. We use this command to replay your code and evaluate the solution it generates.

Replay executes the supplied code. Review third-party code first and run it in an isolated environment with no credentials and restricted file and network access.
