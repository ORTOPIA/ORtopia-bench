# Asymptotic Optimality of Switched Control Policies in a Simple Parallel Server System Under an Extended Heavy Traffic Condition

[简体中文](README.md) · [English](README.en.md)

<a id="english"></a>

**P0505** · General Optimization and Network Modeling

Switched service controls for two customer classes and two servers in heavy traffic

## Business setting

Customers arrive in two classes, wait for service, and leave after one service completion. Either server can serve either class. A controller allocates each server’s time as arrivals and completions are observed. A customer incurs the holding cost of its class throughout its time in the system, including time in service.

<!-- scenario-figure:start -->
![Switched service controls for two customer classes and two servers in heavy traffic](assets/scene_en.png)

Switched service controls for two customer classes and two servers in heavy traffic
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

[LaTeX source](mathematical_model.tex)

![Mathematical model 1/5](assets/mathematical_model/page-01.svg)

![Mathematical model 2/5](assets/mathematical_model/page-02.svg)

![Mathematical model 3/5](assets/mathematical_model/page-03.svg)

![Mathematical model 4/5](assets/mathematical_model/page-04.svg)

![Mathematical model 5/5](assets/mathematical_model/page-05.svg)

<!-- benchmark:compiled-math:end -->

## Statements and reference solutions

[Symbolic statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Full model description](problem_description/model_details.md)

Cost interval of the finite-server scheduling policy.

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

One customer class initially empty, integer arrivals, queue population and departure counts at its two alternative servers.
[Source formula](mathematical_model.tex#L32) · [Row and witnesses](lean/Standard.lean)

Eliminate all four departure processes by their activity-specific potential service counts, preserving class populations, server idleness, observed-departure information and discounted cost.

The probability space, clock, path restrictions and discounted functional are held fixed. Asymptotic optimality of switching thresholds is outside the result.

[L5–18](mathematical_model.tex#L5-L18), [L21–55](mathematical_model.tex#L21-L55) · [Reformulation](lean/ReformulationCheck.lean) · [Equivalence judgement](lean/Judgement.lean)

From the repository root:
~~~sh
python lean/check.py --problem P0505
~~~

<!-- benchmark:paper-citation:start -->
## Paper reference

Rami Atar, Eyal Castiel, Martin I. Reiman (2024). Asymptotic Optimality of Switched Control Policies in a Simple Parallel Server System Under an Extended Heavy Traffic Condition. *Stochastic Systems*. [DOI](https://doi.org/10.1287/stsy.2022.0022) · [PDF](paper.pdf)
<!-- benchmark:paper-citation:end -->


<!-- empirical-data-new20-v1 -->
## Empirical case

[Inspect observed inputs, assumptions, solution and independent verification](empirical_data/empirical_01/README.md)
