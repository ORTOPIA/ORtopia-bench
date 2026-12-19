# Optimal Policies for Dynamic Pricing and Inventory Control with Nonparametric Censored Demands

[简体中文](README.md) · [English](README.en.md)

<a id="english"></a>

**P0516** · Finance and Business

Joint pricing and replenishment using censored demand feedback

## Business setting

In `P_4`, a firm sells one product over a finite horizon. At the start of each period, it observes its inventory, posts a price, and orders enough units to reach a chosen stock level. The order arrives immediately, and the per-unit purchasing cost is zero. The price affects demand, and the stock level determines both how much demand the firm can fill and what it can learn from sales. When the product sells out, any excess demand is lost and its size is unobserved.

<!-- scenario-figure:start -->
![Joint pricing and replenishment using censored demand feedback](assets/scene_en.png)

Joint pricing and replenishment using censored demand feedback
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

[LaTeX source](mathematical_model.tex)

![Mathematical model 1/3](assets/mathematical_model/page-01.svg)

![Mathematical model 2/3](assets/mathematical_model/page-02.svg)

![Mathematical model 3/3](assets/mathematical_model/page-03.svg)

<!-- benchmark:compiled-math:end -->

## Statements and reference solutions

[Symbolic statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Full model description](problem_description/model_details.md)

Profits of one pricing and ordering policy in two demand environments.

[Browse the ten inputs, policies and evaluations](data_instances/README.en.md)

## Reproduction and checking

[Instance generator](generator.py) · [Solver](solver_code/solver.py) · [Checker](solver_code/check_feasibility.py) · [Submission template](solution_template.json)

Run from this problem directory. The checker recomputes the registered policy and its evaluation.

```shell
python generator.py --case small_01 --output regenerated
python solver_code/solver.py --instance-file data_instances/small/I001/instance.json --output reproduced/solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution reproduced/solution.json
```

## Lean verification

On the nonnegative integer grid, sale equals the minimum of demand and stock iff the unmet-demand quantity equals positive excess demand.
[Source formula](mathematical_model.tex#L14-L15) · [Row and witnesses](lean/Standard.lean)

For the same history-dependent price and order-up-to policy, introduce or eliminate the sales and profit paths while retaining stock feasibility, price bounds, inventory transitions and total expected profit.

Admissible histories, shocks and probabilistic operators are inputs. The sales history must use the paper’s information structure. Demand estimation and optimality of oracle or learning policies are outside the proof.

[L6–18](mathematical_model.tex#L6-L18), [L20–31](mathematical_model.tex#L20-L31) · [Reformulation](lean/ReformulationCheck.lean) · [Equivalence judgement](lean/Judgement.lean)

From the repository root:
~~~sh
python lean/check.py --problem P0516
~~~

<!-- benchmark:paper-citation:start -->
## Paper reference

Boxiao Chen, Yining Wang, Yuan Zhou (2024). Optimal Policies for Dynamic Pricing and Inventory Control with Nonparametric Censored Demands. *Management Science*. [DOI](https://doi.org/10.1287/mnsc.2023.4859) · [PDF](paper.pdf)
<!-- benchmark:paper-citation:end -->


<!-- empirical-data-new20-v1 -->
## Empirical case

[Inspect observed inputs, assumptions, solution and independent verification](empirical_data/empirical_01/README.md)
