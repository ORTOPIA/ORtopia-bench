# ORtopia-bench

**English** · [简体中文](README.zh-CN.md) · [ORtopia dataset](https://ortopia.ai/en/dataset/)

ORtopia-bench is an operations research benchmark for large language models. It contains **250 problems** from 14 academic journals across **14 application domains**. Each problem has a small, a medium and a large instance, plus one built from real operational data, for **1,000 instances** in total.

Each problem includes English and Chinese statements, a reference formulation, solver code and a feasibility checker. Results include optimal solutions, reference solutions or objective bounds, depending on the instance.

ORtopia-bench also includes two classes of problems that conventional mathematical programming solvers typically cannot solve directly in full. Problems in the first class generally cannot be reformulated for Gurobi without altering their underlying mathematical structure. For the second class, even in theory, no general algorithm can guarantee an exact answer in finite time for every instance.

## How to evaluate a model

[Download the evaluation kit](https://github.com/ORTOPIA/ORtopia-bench/releases/download/evaluation-250-v1/ORtopia-Evaluation.zip) · [Lean setup](lean/README.md) · [Solver and checker guide](tools/README.md) · [Problem index](tools/generators/problem_index.json)

The kit includes **model evaluation for all 250 problems** and **one small solving example for P0543**. You can also use the current repository. Run the commands from the directory containing `lean/` and `tools/` with Python 3.10 or newer. Keep the two experiments separate. The evaluators run locally and do not call an LLM.

| Experiment | Input to the LLM | Required output | Evaluator |
| --- | --- | --- | --- |
| Valid reformulation | Plain statement without mathematical notation, plus public fields and types for encoding | A JSON abstract syntax tree (AST) for the entire model | [lean/evaluate.py](lean/evaluate.py) |
| End-to-end solving | Statement with mathematical notation and complete data for one instance | Solver code, solution and objective value | [tools/evaluate_solution.py](tools/evaluate_solution.py) |

### 1. Valid reformulation of the mathematical model

Follow the [setup guide](lean/README.md) for Lean 4.8.0 and mathlib v4.8.0. Try the [included P0543 model](lean/whole/examples/P0543.json). The first command checks syntax only. The second runs Lean and should return `"stage": "lean"` and `"whole": "equivalent"`.

```bash
python3 lean/evaluate.py P0543 lean/whole/examples/P0543.json --validate-only
python3 lean/evaluate.py P0543 lean/whole/examples/P0543.json
```

**To evaluate your own models**, export a single input or all 250 inputs into a new directory.

```bash
python3 lean/evaluate.py P0543 --input --lang en --out input.json
python3 lean/evaluate.py --export-all inputs --lang en
```

Ask the LLM to formulate the problem from `statement` and encode it using `coordinates` and the [AST syntax](lean/whole/WHOLE_AST.md). Withhold reference models and example answers. Save the generated `whole-model-1` JSON as `model.json` for a single problem or as `submissions/Pxxxx.json` for each exported ID. IDs are nonconsecutive. Choose the corresponding command.

```bash
python3 lean/evaluate.py P0543 model.json --out verdict.json
python3 lean/evaluate.py --batch submissions --require-all --jobs 4 --out results.json
```

Lean checks the optimization direction, valid input domain and attainable pairs of public decisions and objective values on every valid input. See the [problem-specific scope](lean/whole/readiness.json). For instance, P0502 covers one Bellman step. Only `equivalent` certifies equivalence. `different` refutes it and `unknown` is inconclusive. Inspect `whole_counts`, `stage_counts` and `evaluator_errors` in the batch report. Omit `--require-all` for partial runs and check `missing` for absent IDs.

### 2. End-to-end problem solving

Install the demo dependency in an isolated environment. Replay the [example solver](tools/examples/solve_p0543.py) on P0543 small instance I001 and check the result. Use a new filename for `--solution`.

```bash
python3 -m pip install "numpy>=2,<3"
python3 tools/evaluate_solution.py P0543 small I001 --solver tools/examples/solve_p0543.py --solution answer.json
```

The [problem checker](optimization_problem_sets/12_general_optimization_network_modeling/Integer-Semidefinite-Optimization-With-Rank-At-Most-One_OR%EF%BC%88UTD-24%EF%BC%89_2022/solver_code/check_feasibility.py) should return `passed=true`. Expect the recomputed objective `objective=-2290`, the published optimum `optimum=-2290` and a relative gap of zero.

For an experiment, use the statement under `problem_description/with_symbols/` and every file under `data_instances/<tier>/<case>/`. Replace the example with a reviewed single-file Python solver, or omit `--solver` to check an existing solution. Replay executes code. Use an isolated environment. Each problem checker determines the supported instances and solution format. See the [solver guide](tools/README.md).

## Downloads

Start with **[Starter (4.95 MB)](https://github.com/ORTOPIA/ORtopia-bench/releases/download/downloads-cc939677/ORtopia-Starter.zip)** to explore the dataset. Each ZIP covers all 250 problems. Choose one package to get started without cloning the repository.

| Download | Size | Contents |
| --- | ---: | --- |
| [Starter](https://github.com/ORTOPIA/ORtopia-bench/releases/download/downloads-cc939677/ORtopia-Starter.zip) | 4.95 MB | English and Chinese statements with and without notation, 250 small inputs, solution templates and the problem index |
| [Lite](https://github.com/ORTOPIA/ORtopia-bench/releases/download/downloads-cc939677/ORtopia-Lite.zip) | 24.71 MB | Starter plus reference formulations, solver and checker code, generators, Lean files and small-instance results or bounds |
| [Standard](https://github.com/ORTOPIA/ORtopia-bench/releases/download/downloads-cc939677/ORtopia-Standard.zip) | 40.70 MB | Lite plus medium instances and results, for 500 instances in total |
| [Benchmark](https://github.com/ORTOPIA/ORtopia-bench/releases/download/downloads-cc939677/ORtopia-Benchmark.zip) | 1.68 GB | Standard plus large instances and results, for 750 instances in total |
| [Real-world data by problem](https://github.com/ORTOPIA/ORtopia-bench/releases/download/downloads-cc939677/fetch_data.py) | Varies | Fetch any of the 250 real-world instances and results. Large instances are also available individually. |

Use the [problem index](https://github.com/ORTOPIA/ORtopia-bench/blob/cc939677cf119bb5f8025c056ed02bc495f30116/tools/generators/problem_index.json) to locate each problem after extraction. All ZIPs preserve repository paths and omit display images and real-world data. Install solver and checker dependencies separately.

**Download by problem**

Save [fetch_data.py](https://github.com/ORTOPIA/ORtopia-bench/releases/download/downloads-cc939677/fetch_data.py) in the extracted root and run it with Python 3.8 or later. These commands estimate the size of the real-world data for P0001 and then fetch it. Repeat the download command to resume.

```bash
python fetch_data.py P0001 --dry-run
python fetch_data.py P0001
```

[Usage and release notes](https://github.com/ORTOPIA/ORtopia-bench/releases/tag/downloads-cc939677) · [SHA-256 checksums](https://github.com/ORTOPIA/ORtopia-bench/releases/download/downloads-cc939677/SHA256SUMS.txt)

## Browse by domain

The domains follow the ORtopia website. Counts cover only the problems in this repository. Select a domain to browse its problems or open an example directly.

| Application domain | Problems | Example |
| --- | ---: | --- |
| [Freight and Delivery](optimization_problem_sets/01a_freight_delivery/) | 35 | [P0004 · Assigning delivery orders and setting peak-hour pay](optimization_problem_sets/01a_freight_delivery/Crowdsourced-Last-Mile-Delivery_MSOM%EF%BC%88UTD-24%EF%BC%89_2022/) |
| [Warehousing and Supply Chain Planning](optimization_problem_sets/01b_warehousing_supply_chain_planning/) | 26 | [P0024 · Procuring and delivering nutritious food baskets](optimization_problem_sets/01b_warehousing_supply_chain_planning/Food-Aid-Basket-And-Distribution_OR%EF%BC%88UTD-24%EF%BC%89_2025/) |
| [Manufacturing and Scheduling](optimization_problem_sets/02_industrial_production_scheduling/) | 5 | [P0006 · Planning production and sales across factories](optimization_problem_sets/02_industrial_production_scheduling/Uncertain-Supply-Demand-Production-Planning_IJOC%EF%BC%88UTD-24%EF%BC%89_2025/) |
| [Public Transit and Shared Mobility](optimization_problem_sets/03a_public_transit_shared_mobility/) | 31 | [P0027 · Designing a multimodal transit network](optimization_problem_sets/03a_public_transit_shared_mobility/Adoption-Aware-Multimodal-Transit-Design_IJOC%EF%BC%88UTD-24%EF%BC%89_2024/) |
| [Road Planning and Vehicle Control](optimization_problem_sets/03b_road_planning_vehicle_control/) | 9 | [P0190 · Timing traffic signals and assigning lanes](optimization_problem_sets/03b_road_planning_vehicle_control/Mixed-Traffic-Intersection-And-Lane-Coordination_TRC_2024/) |
| [Urban Rail Transit](optimization_problem_sets/04_urban_rail_transit/) | 8 | [P0151 · Scheduling trains with fleet and passenger constraints](optimization_problem_sets/04_urban_rail_transit/Train-Platoon-And-Fleet-Scheduling_TRB_2024/) |
| [Aviation, Rail and Ports](optimization_problem_sets/05_aviation_rail_maritime_ports/) | 16 | [P0525 · Choosing where and how much to refuel a ship](optimization_problem_sets/05_aviation_rail_maritime_ports/Stochastic-Ship-Refueling_TRE_2017/) |
| [Drones](optimization_problem_sets/06_unmanned_aerial_vehicles/) | 11 | [P0010 · Coordinating couriers and drones for relay deliveries](optimization_problem_sets/06_unmanned_aerial_vehicles/Courier-Drone-Relay-Delivery_TRB_2025/) |
| [Energy and Infrastructure](optimization_problem_sets/07_energy_infrastructure/) | 24 | [P0013 · Scheduling power generation, storage and sales](optimization_problem_sets/07_energy_infrastructure/Electricity-Market-Generation-And-Storage_IJOC%EF%BC%88UTD-24%EF%BC%89_2022/) |
| [Finance and Business](optimization_problem_sets/08_finance_business/) | 37 | [P0115 · Setting ride-hailing fares and driver pay](optimization_problem_sets/08_finance_business/Ridesharing-Pricing-And-Driver-Compensation_TRC_2022/) |
| [Healthcare](optimization_problem_sets/09_healthcare/) | 12 | [P0001 · Scheduling patients across clinical stations](optimization_problem_sets/09_healthcare/Tandem-Clinic-Patient-Appointments_MSOM%EF%BC%88UTD-24%EF%BC%89_2024/) |
| [Emergency Response](optimization_problem_sets/10_emergency_response/) | 6 | [P0018 · Locating emergency drone bases](optimization_problem_sets/10_emergency_response/Opioid-Emergency-Drone-Base-Planning_OR%EF%BC%88UTD-24%EF%BC%89_2025/) |
| [Information and Quantum Technologies](optimization_problem_sets/11_information_quantum_technology/) | 4 | [P0049 · Placing qubits under noise and crosstalk](optimization_problem_sets/11_information_quantum_technology/Noise-Aware-Quantum-Circuit-Mapping_IJOC%EF%BC%88UTD-24%EF%BC%89_2025/) |
| [Optimization and Network Models](optimization_problem_sets/12_general_optimization_network_modeling/) | 26 | [P0537 · Selecting parallel experiments for global optimization](optimization_problem_sets/12_general_optimization_network_modeling/Parallel-Bayesian-Global-Optimization_OR%EF%BC%88UTD-24%EF%BC%89_2020/) |
| **Total** | **250** | |
