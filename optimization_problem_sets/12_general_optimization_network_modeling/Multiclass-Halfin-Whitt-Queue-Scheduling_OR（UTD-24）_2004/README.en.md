# Dynamic Scheduling of a Multiclass Queue in the Halfin–Whitt Heavy Traffic Regime

[简体中文](README.md) · [English](README.en.md)

<a id="english"></a>

**P0507** · General Optimization and Network Modeling

Multiclass queue scheduling in the many-server heavy-traffic regime

## Business setting

A call center has one pool of identical servers, each able to serve every customer class. Customers within a class enter service in arrival order. Service can be interrupted and resumed without penalty or loss of efficiency. When all servers are busy, choosing which class waits affects both the cost of waiting and the risk of abandonment.

<!-- scenario-figure:start -->
![Multiclass queue scheduling in the many-server heavy-traffic regime](assets/scene_en.png)

Multiclass queue scheduling in the many-server heavy-traffic regime
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

[LaTeX source](mathematical_model.tex)

![Mathematical model 1/4](assets/mathematical_model/page-01.svg)

![Mathematical model 2/4](assets/mathematical_model/page-02.svg)

![Mathematical model 3/4](assets/mathematical_model/page-03.svg)

![Mathematical model 4/4](assets/mathematical_model/page-04.svg)

<!-- benchmark:compiled-math:end -->

## Statements and reference solutions

[Symbolic statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Full model description](problem_description/model_details.md)

Cost of the diffusion scheduling policy.

For the diffusion scheduling model in Eqs. (16)–(20), the three small cases, medium_01 and large_01 have optimality proofs. The other five cases report feasible policies and certified cost intervals.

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

Two-class integer specialization of the diffusion scheduling action constraints (17).
[Source formula](mathematical_model.tex#L20-L23) · [Row and witnesses](lean/Standard.lean)

Introduce a waiting feedback for each class and state with qᵢ(x) = xᵢ − uᵢ(x). Introducing or eliminating this feedback preserves action bounds, controlled drift, running cost and attainable discounted cost for each service policy.

The initial state, covariance, discount and diffusion-law evaluation are shared. SDE existence and identification of a finite-server queue with its diffusion limit are outside the theorem.

[L11–23](mathematical_model.tex#L11-L23), [L27–37](mathematical_model.tex#L27-L37), [L39–47](mathematical_model.tex#L39-L47) · [Reformulation](lean/ReformulationCheck.lean) · [Equivalence judgement](lean/Judgement.lean)

From the repository root:
~~~sh
python lean/check.py --problem P0507
~~~

<!-- benchmark:paper-citation:start -->
## Paper reference

J. Michael Harrison, Assaf Zeevi (2004). Dynamic Scheduling of a Multiclass Queue in the Halfin–Whitt Heavy Traffic Regime. *Operations Research*. [DOI](https://doi.org/10.1287/opre.1030.0084) · [PDF](paper.pdf)
<!-- benchmark:paper-citation:end -->


<!-- empirical-data-new20-v1 -->
## Empirical case

[Inspect observed inputs, assumptions, solution and independent verification](empirical_data/empirical_01/README.md)
