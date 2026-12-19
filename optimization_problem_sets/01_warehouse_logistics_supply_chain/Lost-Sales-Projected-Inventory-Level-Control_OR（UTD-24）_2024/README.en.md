# Projected Inventory-Level Policies for Lost Sales Inventory Systems: Asymptotic Optimality in Two Regimes

[简体中文](README.md) · [English](README.en.md)

<a id="english"></a>

**P0519** · Warehousing, Logistics and Supply Chains

Projected inventory targets for lost-sales systems with lead time

## Business setting

A firm reviews inventory at the start of each period. It receives the replenishment due that period, observes its inventory and outstanding orders, and places an order with a fixed lead time. Demand is then filled from available stock. Unfilled demand is lost, and stock left at the end of the period carries over to the next period. The firm chooses a single target for the inventory it expects to have when each new order arrives. It seeks the target that minimizes the long-run expected cost of holding stock and losing sales.

<!-- scenario-figure:start -->
![Projected inventory targets for lost-sales systems with lead time](assets/scene_en.png)

Projected inventory targets for lost-sales systems with lead time
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

[LaTeX source](mathematical_model.tex)

The mixed-Erlang tail certificate in the model appendix applies to earlier cases. The ten published cases use three-point demand and a one-period lead time. Bounds on a bias-function residual enclose each fixed-target policy’s long-run average cost.

![Mathematical model 1/3](assets/mathematical_model/page-01.svg)

![Mathematical model 2/3](assets/mathematical_model/page-02.svg)

![Mathematical model 3/3](assets/mathematical_model/page-03.svg)

<!-- benchmark:compiled-math:end -->

## Statements and reference solutions

[Symbolic statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Full model description](problem_description/model_details.md)

Long-run average cost interval of the inventory policy.

[Browse the ten inputs, policies and evaluations](data_instances/README.en.md)

## Reproduction and checking

[Instance generator](generator.py) · [Solver](solver_code/solver.py) · [Checker](solver_code/check_feasibility.py) · [Submission template](solution_template.json)

Run from this problem directory. The checker recomputes the registered policy and its evaluation.

```shell
python -m pip install -r solver_code/requirements.txt
python generator.py --case small_01 --output regenerated
python solver_code/solver.py --instance-file data_instances/small/I001/instance.json --output reproduced/solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution reproduced/solution.json
```

## Lean verification

On the nonnegative integer grid the positive-part loss formula is equivalent to loss plus fulfilled demand equaling total demand.
[Source formula](mathematical_model.tex#L36-L38) · [Row and witnesses](lean/Standard.lean)

For the same target, stock and order paths, introduce or eliminate ending stock and lost sales period by period. The transformation preserves the pipeline, conditional projected order, and infinite-horizon limsup of average holding and lost-sales costs.

Applies to positive lead times with the conditional expectation, expectation and limsup supplied. Equation (4) specifies the projected order. The cost-rate identity (31), an optimal target level and equality with the optimum over all ordering policies are outside this proof.

[L5–14](mathematical_model.tex#L5-L14), [L18–40](mathematical_model.tex#L18-L40), [L45–56](mathematical_model.tex#L45-L56), [L70–91](mathematical_model.tex#L70-L91) · [Reformulation](lean/ReformulationCheck.lean) · [Equivalence judgement](lean/Judgement.lean)

From the repository root:
~~~sh
python lean/check.py --problem P0519
~~~

<!-- benchmark:paper-citation:start -->
## Paper reference

Willem van Jaarsveld, Joachim Arts (2024). Projected Inventory-Level Policies for Lost Sales Inventory Systems: Asymptotic Optimality in Two Regimes. *Operations Research*. [DOI](https://doi.org/10.1287/opre.2021.0032) · [PDF](paper.pdf)
<!-- benchmark:paper-citation:end -->


<!-- empirical-data-new20-v1 -->
## Empirical case

[Inspect observed inputs, assumptions, solution and independent verification](empirical_data/empirical_01/README.md)
