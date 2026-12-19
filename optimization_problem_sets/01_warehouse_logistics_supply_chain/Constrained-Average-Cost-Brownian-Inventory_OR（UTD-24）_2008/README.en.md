# Impulse Control of Brownian Motion: The Constrained Average Cost Case

[简体中文](README.md) · [English](README.en.md)

**P0523** · Warehouse, Logistics and Supply Chain

Two-sided adjustment of continuous inventory

## Business setting

Inventory fluctuates continuously while a manufacturer supplies production. When inventory reaches zero it can expedite a replenishment. At an upper trigger it can curtail deliveries. Each recurring adjustment has a fixed and a proportional charge. The manufacturer selects two reset levels and one upper trigger to minimize long-run average cost under capacity and adjustment limits.

<!-- benchmark:compiled-math:start -->
## Mathematical model

[LaTeX source](mathematical_model.tex)

![Model 1/4](assets/mathematical_model/page-01.svg)

![Model 2/4](assets/mathematical_model/page-02.svg)

![Model 3/4](assets/mathematical_model/page-03.svg)

![Model 4/4](assets/mathematical_model/page-04.svg)
<!-- benchmark:compiled-math:end -->

## Problem statements and reference solutions

[Symbolic statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Full setting](problem_description/model_details.md)

All ten synthetic instances include a feasible policy and a global value enclosure for the continuous original model, as well as a minimum-cost policy on the finite grid. The default submission uses the grid task. Select `--target continuous` for the original problem. Gurobi and independent block elimination agree for every grid. Each large instance has 2,315,250 variables and 1,157,626 structural equalities. Across all ten, the largest upper bound on grid cost above the continuous optimum is about 0.05226%. [Inputs, results and scopes](data_instances/README.en.md)

## Reproduction and verification

Use Python 3.10 or later with NumPy, mpmath, SciPy and SymPy. The default grid backend also requires gurobipy 13 and a valid license. With `--no-gurobi`, elimination of the occupation-rate balance equations solves the same LP. An interval root test and an independent boundary-value calculation verify the continuous certificates.

```shell
python generator.py --case small_01 --output regenerated
python solver_code/solver.py --instance-file regenerated/instance.json --output reproduced/solution.json
python solver_code/native_check.py --instance-file regenerated/instance.json --solution reproduced/solution.json --output reproduced/check.json
```

[Generator](generator.py) · [Solver](solver_code/solver.py) · [Checker](solver_code/native_check.py) · [Submission template](solution_template.json)

<!-- benchmark:paper-citation:start -->
## Publication

Melda Ormeci, J. G. Dai, John Vande Vate (2008). Impulse Control of Brownian Motion: The Constrained Average Cost Case. *Operations Research*, 56(3), 618–629. [DOI](https://doi.org/10.1287/opre.1060.0380)
<!-- benchmark:paper-citation:end -->

[Journal article](paper.pdf)

<!-- scenario-figure:start -->
## Scenario

![At zero, inventory is raised to q. At the upper trigger S, it is reduced to Q. The control band minimizes long-run average cost subject to capacity and impulse limits.](assets/scene_en.png)

At zero, inventory is raised to q. At the upper trigger S, it is reduced to Q. The control band minimizes long-run average cost subject to capacity and impulse limits.
<!-- scenario-figure:end -->

