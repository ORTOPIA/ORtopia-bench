# Constrained reinforcement learning for the dynamic inventory routing problem under stochastic supply and demand

[简体中文](README.md) · [English](README.en.md)

<a id="english"></a>

**P0501** · Warehousing, Logistics and Supply Chains

Hydrogen inventory, external sales and vehicle dispatch under uncertain supply and demand

## Business setting

A green hydrogen supplier serves geographically dispersed customers by vehicle. Wind and solar generation make daily hydrogen supply uncertain, and customer demand is also uncertain. The supplier must decide how much stock to retain, sell externally, or deliver to each customer. A delivery can prevent lost sales at one customer while leaving less stock for other customers or future days.

<!-- scenario-figure:start -->
![Hydrogen inventory, external sales and vehicle dispatch under uncertain supply and demand](assets/scene_en.png)

Hydrogen inventory, external sales and vehicle dispatch under uncertain supply and demand
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

[LaTeX source](mathematical_model.tex)

![Mathematical model 1/2](assets/mathematical_model/page-01.svg)

![Mathematical model 2/2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

## Statements and reference solutions

[Symbolic statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Full model description](problem_description/model_details.md)

Long-run cost of the cyclic distribution policy.

Each instance’s `columns` field names a companion NPZ containing station data. Keep it beside `instance.json` when copying the input and verify it against `column_sha256`.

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

One customer in the daily post-delivery tank-capacity constraint, with inventories and delivered quantity in integer units.
[Source formula](mathematical_model.tex#L19) · [Row and witnesses](lean/Standard.lean)

Eliminate depot and customer post-decision inventories. Every admissible action retains its overflow sales, shortage costs, clipped successor state and Bellman score for every continuation function.

The result is a one-step substitution for a fixed legal state, fleet and shock law. Existence of a long-run limit and optimality of a computed policy are separate questions.

[L17–32](mathematical_model.tex#L17-L32), [L36–60](mathematical_model.tex#L36-L60) · [Reformulation](lean/ReformulationCheck.lean) · [Equivalence judgement](lean/Judgement.lean)

From the repository root:
~~~sh
python lean/check.py --problem P0501
~~~

<!-- benchmark:paper-citation:start -->
## Paper reference

Umur Hasturk, Kees Jan Roodbergen, Evrim Ursavas, Albert H. Schrotenboer (2026). Constrained reinforcement learning for the dynamic inventory routing problem under stochastic supply and demand. *Transportation Research Part E: Logistics and Transportation Review*. [DOI](https://doi.org/10.1016/j.tre.2026.105207) · [PDF](paper.pdf)
<!-- benchmark:paper-citation:end -->


## Empirical instance

[Data provenance, calibrated inputs, solution and independent verification](empirical_data/empirical_01/README.md)
