# Call center staffing and dynamic service allocation

[English](README.en.md) · [简体中文](README.md)

P0524 · Finance and Business

A call center chooses staffing for each skill pool before demand is known. During the shift, agents can switch among eligible classes while waiting customers may abandon their calls. The operator minimizes the cost of staffing the whole shift plus the expected cost of abandonment.

Achal Bassamboo and Assaf Zeevi, *On a Data-Driven Method for Staffing Large Call Centers*, Operations Research 57(3), 714–726 (2009). [Paper DOI](https://doi.org/10.1287/opre.1080.0602)

## Problem statements

The benchmark implements the population model in Sections 2–3. Each instance specifies the joint law of the arrival intensities. Staffing is fixed before demand materializes, and dispatch decisions use information observed up to the decision time. The paper also considers staffing based only on historical arrival timestamps. The model file describes both information settings.

- [Business setting](problem_description/model_details.md)
- [Symbolic statement](problem_description/with_symbols/problem_statement_symbolic.md)
- [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md)

## Mathematical model

Equations (1)–(4) describe arrivals, service, abandonment and population balance. Equations (5)–(8) define the cost and optimal value. The model file explains the printed notation in equation (5) and the assumptions distinguishing the population problem from the historical-data problem. [Full LaTeX model](mathematical_model.tex)

![Mathematical model, page 1](assets/mathematical_model/page-01.svg)
![Mathematical model, page 2](assets/mathematical_model/page-02.svg)
![Mathematical model, page 3](assets/mathematical_model/page-03.svg)
![Mathematical model, page 4](assets/mathematical_model/page-04.svg)
![Mathematical model, page 5](assets/mathematical_model/page-05.svg)

## Instances and reference policies

Each instance specifies a time horizon, arrival-intensity distribution, customer classes, eligible services and costs. The solver searches over staffing and dispatch policies. The chosen policy uses the observed class populations to look up service reservations and assigns residual capacity by priority. Its expected cost is estimated on 384 independent held-out paths of the continuous-time process.

The table counts variables and constraints in the solved dispatch-table subproblem. Each variable assigns capacity to one eligible service activity in one population bucket. Primal and dual certificates establish optimality for the chosen fitting weights. All ten policies are feasible in the original continuous-time model. Global optimality for that model remains unproved.

<!-- scenario-figure:start -->
## Scenario

![In the small-instance example, either skill pool can handle class A calls, while only pool 2 can handle class B calls. Callers of either class may abandon the queue while waiting.](assets/scene_en.png)

In the small-instance example, either skill pool can handle class A calls, while only pool 2 can handle class B calls. Callers of either class may abandon the queue while waiting.
<!-- scenario-figure:end -->

| Instance | Dispatch variables | Structural constraints | Individually nonredundant constraints | Estimated policy cost | Cumulative solve time (s) |
|---|---:|---:|---:|---:|---:|
| [I001 · small_01](data_instances/small/I001/solution.json) | 108 | 144 | 123 | 487.073 | 29.55 |
| [I002 · small_02](data_instances/small/I002/solution.json) | 108 | 144 | 124 | 491.711 | 21.45 |
| [I003 · small_03](data_instances/small/I003/solution.json) | 108 | 144 | 124 | 521.872 | 21.48 |
| [I004 · medium_01](data_instances/medium/I004/solution.json) | 10,584 | 12,096 | 10,506 | 1,137.162 | 27.31 |
| [I005 · medium_02](data_instances/medium/I005/solution.json) | 10,584 | 12,096 | 10,278 | 904.424 | 26.65 |
| [I006 · medium_03](data_instances/medium/I006/solution.json) | 10,584 | 12,096 | 10,128 | 1,087.989 | 27.26 |
| [I007 · medium_04](data_instances/medium/I007/solution.json) | 10,584 | 12,096 | 10,134 | 1,045.152 | 26.16 |
| [I008 · large_01](data_instances/large/I008/solution.json) | 1,228,800 | 1,310,720 | 1,160,192 | 2,652.774 | 1,211.94 |
| [I009 · large_02](data_instances/large/I009/solution.json) | 1,228,800 | 1,310,720 | 1,145,856 | 2,964.672 | 1,019.88 |
| [I010 · large_03](data_instances/large/I010/solution.json) | 1,228,800 | 1,310,720 | 1,158,144 | 2,801.803 | 810.15 |

Per-instance records include a 99% confidence interval for the policy mean, deterministic bounds on the original optimal value, and a paired comparison with the previous priority policy. The cumulative solve budget is 3,600 seconds per instance. [Archived verification results](solver_code/evidence/explicit_delivery.json)

## Generation, solving and verification

Run these commands from this problem directory. The first two write regenerated inputs and fresh solutions to the specified directories. The final two verify the archived results and the fresh solutions, respectively.

```sh
python generator.py --all --out generated
python solver_code/solver.py --all --out fresh-results
python solver_code/check_feasibility.py --all
python solver_code/check_feasibility.py --all --results fresh-results
```
