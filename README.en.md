# ORtopia-bench

**English** · [简体中文](README.zh-CN.md) · [ORtopia dataset](https://ortopia.ai/en/dataset/)

ORtopia-bench is an operations research benchmark for large language models. It contains **250 problems** from 14 academic journals across **14 application domains**. Each problem has a small, a medium and a large instance, plus one built from real operational data, for **1,000 instances** in total.

Each problem includes English and Chinese statements, a reference formulation, solver code and a feasibility checker. Results include optimal solutions, reference solutions or objective bounds, depending on the instance.

ORtopia-bench also includes two classes of problems that conventional mathematical programming solvers typically cannot solve directly in full. Problems in the first class generally cannot be reformulated for Gurobi without altering their underlying mathematical structure. For the second class, even in theory, no general algorithm can guarantee an exact answer in finite time for every instance.

## How to evaluate a model

### 1. Check a mathematical model with Lean

[Download the Lean evaluator](https://github.com/ORTOPIA/ORtopia-bench/releases/download/lean-250-v4.3/ORtopia-Lean.zip) · [Setup and batch grading](lean/README.md) · [AST format](lean/whole/WHOLE_AST.md)

Lean uses [`PlanGraph.Equivalent`](lean/whole/PlanGraph.lean) to check reformulations. The optimization directions must agree. Under the reference assumptions, each feasible solution of either model must have a counterpart in the other with the same public plan and exactly the same objective value. Formulas need no one-to-one correspondence, and input domains need not match. Each submission has a 3600-second verification limit.

After [setting up Lean](lean/README.md), run [lean/evaluate.py](lean/evaluate.py) from the repository or extracted package root. For any of the 250 problems, replace `P0543` throughout with your [problem ID](tools/generators/problem_index.json).

**Formulate the model independently.** Give the LLM only the `statement` in `input.json`. Ask it to choose its own symbols and describe each set, index, parameter, decision variable, constraint and objective in Chinese.

```bash
python3 lean/evaluate.py P0543 --input --lang en --out input.json
```

**Encode the model.** Once the formulation is complete, export the field dictionary. Save the [annotated JSON AST](lean/whole/WHOLE_AST.md) as `model.json`. The evaluator matches fields by their Chinese `meaning` in `bindings` and translates the AST into Lean automatically.

```bash
python3 lean/evaluate.py P0543 --schema --out schema.json
```

**Check the model with Lean.**

```bash
python3 lean/evaluate.py P0543 model.json --out verdict.json
```

Read `whole` in `verdict.json`. `equivalent` means Lean proved equivalence, `different` means Lean disproved it, and `unknown` means the proof search was inconclusive. A timeout returns `not-graded` with `stage` set to `referee-timeout`.

### 2. End-to-end problem solving

You complete steps 1–3. Once you submit the solver, we handle step 4.

**Step 1. Prepare the three inputs for the LLM**

Run this command from the repository root. If you use a download package, first save [prepare.py](https://raw.githubusercontent.com/ORTOPIA/ORtopia-bench/main/prepare.py) in the extracted directory containing `tools/` and `optimization_problem_sets/`.

```bash
python prepare.py P0543 small I001
```

**Purpose**　Collect the symbolic problem statement, all data for the selected instance and the JSON solution template.

**Inputs**　[Problem ID](tools/generators/problem_index.json) `P0543`, tier `small` and instance ID `I001`. The statement is in English by default. Add `--lang zh` for Chinese.

**Output**　This example creates three files in `inputs/`. Give the LLM every file listed by the command.

- `problem.md` contains the symbolic statement.
- `instance.json` contains the instance data. The script also copies any other files in the selected instance directory, preserving subdirectories.
- `solution_template.json` specifies the fields and encoding of the solution.

**Step 2. Design your own prompts and workflow**

You decide how to use the LLM to develop the solver. You can generate the entire program in one pass or use several rounds to analyze the problem, design an algorithm, write code and debug it.

**Step 3. Submit the solver code**

Save the final solver as one Python file, `my_solver.py`, using the [replay interface](tools/README.md#3-submit-the-solver-code) for input and output. Submit this file with the problem ID, tier, case ID and required dependencies. You do not need to submit prompts, chat transcripts, solution files or run logs.

**Step 4. We replay and evaluate your code**

We run your solver on the original instance data. The problem’s checker verifies feasibility and recomputes the objective. We then calculate the relative gap (Gap). For instances registered with a reference value, `reference_passed` is true only when the feasible objective equals or improves on that reference in the problem’s objective direction. [See a worked example and the evaluation command](tools/README.md)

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
