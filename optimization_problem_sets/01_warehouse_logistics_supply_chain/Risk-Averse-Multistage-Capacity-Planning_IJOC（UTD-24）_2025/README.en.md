# Risk-averse multistage facility capacity planning

[English](README.en.md) · [简体中文](README.md#chinese)


P0521 · Warehousing, Logistics and Supply Chains

Choose capacity additions and customer allocations after observing each node’s demand. Capacity carries over along each history. The objective trades expected cost against conditional tail risk.

X. Yu & S. Shen, *On the Value of Risk-Averse Multistage Stochastic Programming in Capacity Planning*, INFORMS Journal on Computing (2025). [DOI](https://doi.org/10.1287/ijoc.2023.0396)

## Problem statements

- [Business setting](problem_description/model_details.md)
- [Symbolic statement](problem_description/with_symbols/problem_statement_symbolic.md)
- [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md)

## Mathematical model

[LaTeX](mathematical_model.tex)

![Equation (8)](assets/mathematical_model/page-01.svg)
![Equation (8)](assets/mathematical_model/page-02.svg)
![Equation (8)](assets/mathematical_model/page-03.svg)

## Instances and solutions

Each optimum is for the full multistage model (8). The NPZ contains acquisition, allocation, threshold and excess variables at the original resolution. The checker recomputes the objective and every structural constraint. Optimality for the archived policies is supported by the Gurobi bound and a separate HiGHS solve after exact tariff grouping.

<!-- scenario-figure:start -->
## Scenario

![After observing demand, the operator can add facility capacity and allocate service to customer sites. The plan weighs expected cost and the risk of unusually high costs.](assets/scene_en.png)

After observing demand, the operator can add facility capacity and allocate service to customer sites. The plan weighs expected cost and the risk of unusually high costs.
<!-- scenario-figure:end -->

| Case | Variables | Constraints | Optimum |
|---|---:|---:|---:|
| [small/I001](data_instances/small/I001/) | 366 | 139 | 11,656.125000 |
| [small/I002](data_instances/small/I002/) | 366 | 139 | 12,093.750000 |
| [small/I003](data_instances/small/I003/) | 366 | 139 | 10,286.000000 |
| [medium/I001](data_instances/medium/I001/) | 30,441 | 10,184 | 575,104.093750 |
| [medium/I002](data_instances/medium/I002/) | 30,441 | 10,184 | 567,421.375000 |
| [medium/I003](data_instances/medium/I003/) | 30,441 | 10,184 | 539,685.437500 |
| [medium/I004](data_instances/medium/I004/) | 30,441 | 10,184 | 562,371.781250 |
| [large/I001](data_instances/large/I001/) | 3,000,318 | 1,000,183 | 35,720,469.859375 |
| [large/I002](data_instances/large/I002/) | 3,000,318 | 1,000,183 | 33,190,221.031250 |
| [large/I003](data_instances/large/I003/) | 3,000,318 | 1,000,183 | 34,249,557.000000 |

## Reproduction

Python 3 · NumPy · SciPy · gurobipy (Gurobi 13).

~~~sh
python generator.py --case small_01 --output regenerated
python solver_code/solver.py --instance-file regenerated/instance.json --output work/solution.json --mode full
python solver_code/native_check.py --instance-file regenerated/instance.json --solution work/solution.json
~~~

Keep the NPZ returned by the solver beside the solution JSON. The checker uses NumPy only.

Tier-qualified case names take an output directory, for example `--case medium_01 --output regenerated`. The legacy global aliases I001–I010 still take an output file: `--case I004 --output work/input.json` generates `medium_01`. Public directory numbering starts at I001 within each tier.

## Submissions and checks

Fill the [problem template](solution_template.json) or an instance-specific template with the case ID, objective, policy NPZ file name and its SHA-256. Keep the instance fingerprint and remove the `template` field. Place the candidate JSON beside the NPZ. The checker uses the original decision array precision and independently replays inventory, demand, capacity, tail risk and the objective of (8).

Use `--export-standard` to generate the official envelope for a verified native policy. Keep the exported envelope beside the same NPZ.

~~~sh
python solver_code/native_check.py --instance-file regenerated/instance.json --solution work/solution.json --export-standard work/submission.json
python solver_code/native_check.py --instance-file regenerated/instance.json --solution work/submission.json
~~~

[Publisher article page](https://doi.org/10.1287/ijoc.2023.0396)

[Author manuscript with appendix](paper.pdf)
