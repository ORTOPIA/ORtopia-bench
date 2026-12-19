# Inventory Control and Learning for One-Warehouse Multistore System with Censored Demand

[简体中文](README.md) · [English](README.en.md)

<a id="english"></a>

**P0514** · Warehousing, Logistics and Supply Chains

Warehouse-to-store inventory allocation and learning from censored sales

## Business setting

A fast-fashion retailer begins a selling season with a fixed quantity of a product in one central warehouse. Each period, it decides how much to send to each store and how much to retain for later periods. The warehouse receives no further replenishment. Stock is nonperishable, and shipments go directly from the warehouse to stores and arrive immediately. When a store sells out, the retailer observes how many units it sold, while any demand beyond those sales remains unobserved. Formulation (P) describes this allocation problem as a finite-horizon stochastic control problem under bounded continuous demand.

<!-- scenario-figure:start -->
![Warehouse-to-store inventory allocation and learning from censored sales](assets/scene_en.png)

Warehouse-to-store inventory allocation and learning from censored sales
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

[LaTeX source](mathematical_model.tex)

The inventory-probing experiments, DBS tuning and theorem checks in the model appendix apply to earlier cases. The ten published cases evaluate equal shipments over two periods and report exact expected costs in two continuous-demand environments.

![Mathematical model 1/3](assets/mathematical_model/page-01.svg)

![Mathematical model 2/3](assets/mathematical_model/page-02.svg)

![Mathematical model 3/3](assets/mathematical_model/page-03.svg)

<!-- benchmark:compiled-math:end -->

## Statements and reference solutions

[Symbolic statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Full model description](problem_description/model_details.md)

Costs of one allocation policy in two demand environments.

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

At one store and period, order-up-to stock covers opening inventory exactly when the shipment is nonnegative, checked on the nonnegative integer grid.
[Source formula](mathematical_model.tex#L15-L16) · [Row and witnesses](lean/Standard.lean)

For the same history-dependent shipment rule and cost, convert order-up-to levels to shipments and back while preserving store transitions, the warehouse-wide limit, disposal charge and expected policy cost.

The observation tree, demand, expectation and almost-sure operators are inputs. Scalar cancellation and order translation are required. Demand density assumptions, DBS and its regret bounds are outside the proof.

[L7–31](mathematical_model.tex#L7-L31), [L47–61](mathematical_model.tex#L47-L61) · [Reformulation](lean/ReformulationCheck.lean) · [Equivalence judgement](lean/Judgement.lean)

From the repository root:
~~~sh
python lean/check.py --problem P0514
~~~

<!-- benchmark:paper-citation:start -->
## Paper reference

Recep Yusuf Bekci, Mehmet Gümüş, Sentao Miao (2023). Inventory Control and Learning for One-Warehouse Multistore System with Censored Demand. *Operations Research*. [DOI](https://doi.org/10.1287/opre.2021.0694) · [PDF](paper.pdf)
<!-- benchmark:paper-citation:end -->


<!-- empirical-data-new20-v1 -->
## Empirical case

[Inspect observed inputs, assumptions, solution and independent verification](empirical_data/empirical_01/README.md)
