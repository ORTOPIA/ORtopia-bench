# ORtopia-bench

**English** · [简体中文](README.zh-CN.md) · [ORtopia dataset](https://ortopia.ai/en/dataset/)

ORtopia-bench is an operations research benchmark for large language models. It contains **250 problems** from 14 academic journals across **14 application domains**. Each problem has a small, a medium and a large instance, plus one built from real operational data, for **1,000 instances** in total.

Each problem includes English and Chinese statements, a reference formulation, solver code and a feasibility checker. Results include optimal solutions, reference solutions or objective bounds, depending on the instance.

ORtopia-bench also includes two classes of problems that conventional mathematical programming solvers typically cannot solve directly in full. Problems in the first class generally cannot be reformulated for Gurobi without altering their underlying mathematical structure. For the second class, even in theory, no general algorithm can guarantee an exact answer in finite time for every instance.

## How to evaluate a model

### 1. Check mathematical reformulations with Lean

[Download the 250-problem Lean evaluator](https://github.com/ORTOPIA/ORtopia-bench/releases/download/downloads-e04cd250/ORtopia-Lean.zip) · [Setup and usage](lean/README.md) · [AST syntax](lean/whole/WHOLE_AST.md) · [Problem-specific scope](lean/whole/readiness.json)

Give the LLM the **plain statement without mathematical notation** and ask it to encode its formulation as a JSON abstract syntax tree (AST). Run [lean/evaluate.py](lean/evaluate.py) with the problem ID and model AST to invoke Lean. This check requires no numerical instance, solver code or optimal solution.

The [Lean definition of equivalence](lean/lean_equivalence/ModelJudge.lean) requires the same optimization direction and valid input domain. For every valid input, every attainable pair of public decisions and objective value in either model must also be attainable in the other. Auxiliary variables are allowed if projection preserves these pairs.

**Run a Lean check first.** Follow the [setup instructions](lean/README.md) for Python 3.10 or newer, Lean 4.8.0 and mathlib v4.8.0. From the extracted root directory, check the [included P0543 model](lean/whole/examples/P0543.json).

```bash
python3 lean/evaluate.py P0543 lean/whole/examples/P0543.json
```

Expect `"stage": "lean"` and `"whole": "equivalent"`. Adding `--validate-only` checks syntax only and cannot establish equivalence.

**Check your own formulations.** Export one input or all 250 inputs. The full export requires a new directory.

```bash
python3 lean/evaluate.py P0543 --input --lang en --out input.json
python3 lean/evaluate.py --export-all inputs --lang en
```

Ask the LLM to formulate the problem from `statement` and encode it as `whole-model-1` JSON using `coordinates` and the [AST syntax](lean/whole/WHOLE_AST.md). Withhold reference models and sample answers. The evaluator runs locally and does not call an LLM. Save one model as `model.json` or use `submissions/Pxxxx.json` for each exported ID. IDs are nonconsecutive. Choose the corresponding command.

```bash
python3 lean/evaluate.py P0543 model.json --out verdict.json
python3 lean/evaluate.py --batch submissions --require-all --jobs 4 --out results.json
```

Read `whole` in the single-problem report. Only `equivalent` certifies equivalence. `different` refutes it and `unknown` is inconclusive. Inspect `whole_counts`, `stage_counts` and `evaluator_errors` in the batch report. Omit `--require-all` for partial runs and check `missing` for absent IDs.

All 250 problems accept new whole-model submissions within their published `reference_scope`. For instance, P0502 covers one Bellman step given the observed state and continuation value. The [Lean guide](lean/README.md) explains assumptions, conditional judgments and historical proof replay.

### 2. End-to-end problem solving

[Download the evaluation kit](https://github.com/ORTOPIA/ORtopia-bench/releases/download/downloads-e04cd250/ORtopia-Evaluation.zip) · [Example solver](tools/examples/solve_p0543.py) · [Evaluator](tools/evaluate_solution.py) · [Solver guide](tools/README.md)

**Submit runnable solver source code.** We run your code on the designated instance and independently check the solution it produces. There is no need to submit a separate answer or objective. An answer, screenshot or run log alone cannot be evaluated by replay.

1. **The submitter writes the solver.** Use the statement with mathematical notation in `problem_description/with_symbols/` and the complete instance data. Write a single Python file yourself or have an LLM generate it. Compute the solution from the input without hard-coding answers or reading reference solutions.
2. **We replay the code.** We copy the submitted file and original instance data to a fresh temporary directory and run the solver with `--solver`. The solver writes the solution file. A timeout, execution error or missing output leaves the replay incomplete.
3. **We check and score the result.** The problem’s independent checker validates the generated solution and recomputes the objective within its stated scope. A successful replay requires exit code 0, `replayed=true` and `passed=true`. The evaluator computes the relative **Gap** when the verified objective and a matching published optimum are comparable. A missing gap (`null`) does not mean zero.

#### Run the automated example

**1. Prepare the files.** Unzip the evaluation kit and open a terminal in `ORtopia-Evaluation/`, or use the current repository root. The kit includes just this one solving instance. Use the repository for other problems. You should see `tools/evaluate_solution.py` and `optimization_problem_sets/`. Use Python 3.10 or newer. Preserve the original line endings to avoid fingerprint errors. For a fresh Git clone, add `-c core.autocrlf=false` to `git clone`. The separate Lean and Starter downloads omit this evaluator.

**2. Run one block below.** It creates a Python environment, installs NumPy 2.x and replays the example solver as a submission on **P0543 / small / I001**. The solver reconstructs the instance from its seed and enumerates sign choices. The evaluator checks the answer, then checks the saved file again with the solver disabled. Each run prints a fresh directory under `runs/`. The 120-second timeout applies separately to each solver or checker process. The example runs locally without an LLM or a Lean installation.

<details>
<summary><strong>Linux / macOS (Bash, using python3)</strong></summary>

```bash
(
  set -eu
  py=.venv-ortopia/bin/python
  if [ ! -x "$py" ]; then python3 -m venv .venv-ortopia; fi
  "$py" -m pip install "numpy>=2,<3"

  mkdir -p runs
  out=$(mktemp -d runs/P0543-small-I001.XXXXXXXX)
  echo "Results in $out"
  cmd=("$py" tools/evaluate_solution.py P0543 small I001
       --solution "$out/answer.json" --timeout 120)

  "${cmd[@]}" --solver tools/examples/solve_p0543.py > "$out/solve.json"
  "${cmd[@]}" > "$out/check.json"

  "$py" - "$out" <<'PY'
import json, sys
from pathlib import Path

for name, replay in [("solve", True), ("check", False)]:
    report = Path(sys.argv[1]) / (name + ".json")
    r = json.loads(report.read_bytes())
    if not (r["replayed"] is replay and r["passed"] is True
            and r["objective"] == r["optimum"] == -2290 and r["gap"] == 0):
        raise SystemExit(f"Unexpected result in {report}")
    print(name, "OK", r["objective"], r["gap"])
PY
)
```

</details>

<details>
<summary><strong>Windows (PowerShell, using python)</strong></summary>

```powershell
& {
    $ErrorActionPreference = 'Stop'
    $py = '.\.venv-ortopia\Scripts\python.exe'
    if (-not (Test-Path $py)) { python -m venv .venv-ortopia }
    & $py -m pip install "numpy>=2,<3"
    if ($LASTEXITCODE -ne 0) { throw 'NumPy installation failed' }

    $out = "runs/P0543-small-I001.$([guid]::NewGuid())"
    New-Item -ItemType Directory -Path $out -Force | Out-Null
    Write-Host "Results in $out"
    $cmd = @('tools/evaluate_solution.py', 'P0543', 'small', 'I001',
             '--solution', "$out/answer.json", '--timeout', '120')

    foreach ($stage in 'solve', 'check') {
        $extra = @()
        if ($stage -eq 'solve') { $extra = @('--solver', 'tools/examples/solve_p0543.py') }
        $json = & $py @cmd @extra
        $code = $LASTEXITCODE
        $json | Set-Content -Encoding utf8 -LiteralPath "$out/$stage.json"
        if ($code -ne 0) { throw "Exit $code. Check $out/$stage.json" }
        $r = $json | ConvertFrom-Json
        if ($r.replayed -ne ($stage -eq 'solve') -or $r.passed -ne $true -or
            $r.objective -ne -2290 -or $r.optimum -ne -2290 -or $r.gap -ne 0) {
            throw "Unexpected result in $out/$stage.json"
        }
        Write-Host "$stage OK $($r.objective) $($r.gap)"
    }
}
```

</details>

**3. Check the result.** Both `solve OK` and `check OK` should appear. For this instance both reports must show `passed=true`, `objective=-2290`, `optimum=-2290` and `gap=0`. The block stops if any check fails.

| File in the printed directory | What it contains |
| --- | --- |
| `answer.json` | The answer written during replay, including the example’s decision witness and claimed value. |
| `solve.json` | The first check immediately after running the solver, with `replayed=true`. |
| `check.json` | The check of that same saved answer without `--solver`, with `replayed=false`. |

The evaluator exits with 0 for a pass, 1 for a rejection and 2 for an inconclusive check or execution error. If it stops, inspect the terminal output and `reason` or `checker.reason` in the last report.

#### Submit your solver

1. Find the problem in the [index](tools/generators/problem_index.json) and select an actual `data_instances/<tier>/<case>/` directory. Preserve adjacent files such as `data.npz`. If using an LLM, give it the statement, complete inputs, reconstruction rules and tier-specific answer format. Withhold reference answers, proofs, reference solvers and checker source.
2. Submit one Python source file such as `my_solver.py`. Identify the problem, tier, case and dependencies. Read the instance JSON from the path in `sys.argv[1]` and write the required solution JSON to the path in `sys.argv[2]`. Locate any attachments relative to the input file. Printing an objective alone leaves no solution to check.
3. You can test the same command locally. For evaluation we run the submitted program again on our own copy of the original instance.

#### Replay a submission as the evaluator

Review the code first. Install dependencies in an isolated environment without credentials, restrict network and file access, and keep original inputs, reference files and checkers read-only. A temporary directory and Python virtual environment alone cannot contain untrusted code.

Run this command from the repository or evaluation kit root. Substitute the program path, problem ID, tier and case. Use a fresh output path outside `optimization_problem_sets/` for every replay. For the example environment, replace `python` with `.venv-ortopia/bin/python` on Linux or macOS, or `.\.venv-ortopia\Scripts\python.exe` on Windows.

```text
python tools/evaluate_solution.py P0543 small I001 --solver my_solver.py --solution my_answer.json --timeout 120
```

Inspect the JSON report printed by the command. `replayed=true` means the solver exited successfully and its output file was saved. Check `passed` for validity. Scoring uses the objective verified by the checker. Omitting `--solver` only checks a saved file and yields `replayed=false`, which cannot count as a submission replay. The example’s expected score applies only to P0543 small/I001.

## Downloads

Start with **[Starter (4.94 MB)](https://github.com/ORTOPIA/ORtopia-bench/releases/download/downloads-e04cd250/ORtopia-Starter.zip)** to explore the dataset. Each ZIP covers all 250 problems. Choose one package to get started without cloning the repository.

| Download | Size | Contents |
| --- | ---: | --- |
| [Starter](https://github.com/ORTOPIA/ORtopia-bench/releases/download/downloads-e04cd250/ORtopia-Starter.zip) | 4.94 MB | English and Chinese statements with and without notation, 250 small inputs, solution templates and the problem index |
| [Lite](https://github.com/ORTOPIA/ORtopia-bench/releases/download/downloads-e04cd250/ORtopia-Lite.zip) | 30.49 MB | Starter plus reference formulations, solver and checker code, generators, Lean files and small-instance results or bounds |
| [Standard](https://github.com/ORTOPIA/ORtopia-bench/releases/download/downloads-e04cd250/ORtopia-Standard.zip) | 46.48 MB | Lite plus medium instances and results, for 500 instances in total |
| [Benchmark](https://github.com/ORTOPIA/ORtopia-bench/releases/download/downloads-e04cd250/ORtopia-Benchmark.zip) | 1.69 GB | Standard plus large instances and results, for 750 instances in total |
| [Real-world data by problem](https://github.com/ORTOPIA/ORtopia-bench/releases/download/downloads-e04cd250/fetch_data.py) | Varies | Fetch any of the 250 real-world instances and results. Large instances are also available individually. |

Use the [problem index](https://github.com/ORTOPIA/ORtopia-bench/blob/e04cd2505bb0990ad6f1441edf0427f37db19db9/tools/generators/problem_index.json) to locate each problem after extraction. All ZIPs preserve repository paths and omit display images and real-world data. Install solver and checker dependencies separately.

**Download by problem**

Save [fetch_data.py](https://github.com/ORTOPIA/ORtopia-bench/releases/download/downloads-e04cd250/fetch_data.py) in the extracted root and run it with Python 3.8 or later. These commands estimate the size of the real-world data for P0001 and then fetch it. Repeat the download command to resume.

```bash
python fetch_data.py P0001 --dry-run
python fetch_data.py P0001
```

[Usage and release notes](https://github.com/ORTOPIA/ORtopia-bench/releases/tag/downloads-e04cd250) · [SHA-256 checksums](https://github.com/ORTOPIA/ORtopia-bench/releases/download/downloads-e04cd250/SHA256SUMS.txt)

## Browse by domain

The domains follow the ORtopia website. Counts cover only the problems in this repository. Select a domain to browse its problems or open an example directly.

| Application domain | Problems | Example |
| --- | ---: | --- |
| [Freight and Delivery](optimization_problem_sets/01a_freight_delivery/) | 35 | [P0004 · Assigning delivery orders and setting peak-hour pay](optimization_problem_sets/01a_freight_delivery/Crowdsourced-Last-Mile-Delivery_MSOM%28UTD-24%29_2022/) |
| [Warehousing and Supply Chain Planning](optimization_problem_sets/01b_warehousing_supply_chain_planning/) | 26 | [P0024 · Procuring and delivering nutritious food baskets](optimization_problem_sets/01b_warehousing_supply_chain_planning/Food-Aid-Basket-And-Distribution_OR%28UTD-24%29_2025/) |
| [Manufacturing and Scheduling](optimization_problem_sets/02_industrial_production_scheduling/) | 5 | [P0006 · Planning production and sales across factories](optimization_problem_sets/02_industrial_production_scheduling/Uncertain-Supply-Demand-Production-Planning_IJOC%28UTD-24%29_2025/) |
| [Public Transit and Shared Mobility](optimization_problem_sets/03a_public_transit_shared_mobility/) | 31 | [P0027 · Designing a multimodal transit network](optimization_problem_sets/03a_public_transit_shared_mobility/Adoption-Aware-Multimodal-Transit-Design_IJOC%28UTD-24%29_2024/) |
| [Road Planning and Vehicle Control](optimization_problem_sets/03b_road_planning_vehicle_control/) | 9 | [P0190 · Timing traffic signals and assigning lanes](optimization_problem_sets/03b_road_planning_vehicle_control/Mixed-Traffic-Intersection-And-Lane-Coordination_TRC_2024/) |
| [Urban Rail Transit](optimization_problem_sets/04_urban_rail_transit/) | 8 | [P0151 · Scheduling trains with fleet and passenger constraints](optimization_problem_sets/04_urban_rail_transit/Train-Platoon-And-Fleet-Scheduling_TRB_2024/) |
| [Aviation, Rail and Ports](optimization_problem_sets/05_aviation_rail_maritime_ports/) | 16 | [P0525 · Choosing where and how much to refuel a ship](optimization_problem_sets/05_aviation_rail_maritime_ports/Stochastic-Ship-Refueling_TRE_2017/) |
| [Drones](optimization_problem_sets/06_unmanned_aerial_vehicles/) | 11 | [P0010 · Coordinating couriers and drones for relay deliveries](optimization_problem_sets/06_unmanned_aerial_vehicles/Courier-Drone-Relay-Delivery_TRB_2025/) |
| [Energy and Infrastructure](optimization_problem_sets/07_energy_infrastructure/) | 24 | [P0013 · Scheduling power generation, storage and sales](optimization_problem_sets/07_energy_infrastructure/Electricity-Market-Generation-And-Storage_IJOC%28UTD-24%29_2022/) |
| [Finance and Business](optimization_problem_sets/08_finance_business/) | 37 | [P0115 · Setting ride-hailing fares and driver pay](optimization_problem_sets/08_finance_business/Ridesharing-Pricing-And-Driver-Compensation_TRC_2022/) |
| [Healthcare](optimization_problem_sets/09_healthcare/) | 12 | [P0001 · Scheduling patients across clinical stations](optimization_problem_sets/09_healthcare/Tandem-Clinic-Patient-Appointments_MSOM%28UTD-24%29_2024/) |
| [Emergency Response](optimization_problem_sets/10_emergency_response/) | 6 | [P0018 · Locating emergency drone bases](optimization_problem_sets/10_emergency_response/Opioid-Emergency-Drone-Base-Planning_OR%28UTD-24%29_2025/) |
| [Information and Quantum Technologies](optimization_problem_sets/11_information_quantum_technology/) | 4 | [P0049 · Placing qubits under noise and crosstalk](optimization_problem_sets/11_information_quantum_technology/Noise-Aware-Quantum-Circuit-Mapping_IJOC%28UTD-24%29_2025/) |
| [Optimization and Network Models](optimization_problem_sets/12_general_optimization_network_modeling/) | 26 | [P0537 · Selecting parallel experiments for global optimization](optimization_problem_sets/12_general_optimization_network_modeling/Parallel-Bayesian-Global-Optimization_OR%28UTD-24%29_2020/) |
| **Total** | **250** | |
