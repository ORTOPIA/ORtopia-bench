# Dynamic Scheduling for Parallel Server Systems in Heavy Traffic: Graphical Structure, Decoupled Workload Matrix and Some Sufficient Conditions for Solvability of the Brownian Control Problem

[简体中文](README.md) · [English](README.en.md)

<a id="english"></a>

**P0506** · General Optimization and Network Modeling

Reflected Brownian workload control for parallel server networks

## Business setting

An initially empty system has an infinite-capacity buffer for each job class. Jobs arrive from outside, receive one service, and leave. Heterogeneous servers operate in parallel. A server may handle several classes, and a class may be eligible for service at several servers. A scheduling decision therefore affects both the jobs accumulating in a buffer and the capacity available to other classes. The manager seeks to minimize expected discounted holding cost.

<!-- scenario-figure:start -->
![Reflected Brownian workload control for parallel server networks](assets/scene_en.png)

Reflected Brownian workload control for parallel server networks
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

[LaTeX source](mathematical_model.tex)

![Mathematical model 1/7](assets/mathematical_model/page-01.svg)

![Mathematical model 2/7](assets/mathematical_model/page-02.svg)

![Mathematical model 3/7](assets/mathematical_model/page-03.svg)

![Mathematical model 4/7](assets/mathematical_model/page-04.svg)

![Mathematical model 5/7](assets/mathematical_model/page-05.svg)

![Mathematical model 6/7](assets/mathematical_model/page-06.svg)

![Mathematical model 7/7](assets/mathematical_model/page-07.svg)

<!-- benchmark:compiled-math:end -->

## Statements and reference solutions

[Symbolic statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Full model description](problem_description/model_details.md)

Cost of the Brownian workload control policy.

All ten policies are proved optimal for the Brownian workload control formulation in Eq. (7.2). Each case reports either a closed-form cost or a certified numerical interval.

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

One workload coordinate on an integer slice after evaluating the matrix displacement; both free Brownian input and control displacement may be signed.
[Source formula](mathematical_model.tex#L28-L29) · [Row and witnesses](lean/Standard.lean)

On a fixed filtered Brownian space eliminate the workload process up to indistinguishability, preserving the control, workload cone and cost. Two admissible column maps additionally give equality of attainable costs between full and reduced controls.

Brownian input, matrix action, cost invariance under indistinguishability and regularity/adaptation of the canonical sum are supplied. The column theorem additionally requires witness maps in both directions; graph-theoretic cone equality and convergence of the finite queue are separate results.

[L15–47](mathematical_model.tex#L15-L47), [L270–284](mathematical_model.tex#L270-L284) · [Reformulation](lean/ReformulationCheck.lean) · [Equivalence judgement](lean/Judgement.lean)

From the repository root:
~~~sh
python lean/check.py --problem P0506
~~~

<!-- benchmark:paper-citation:start -->
## Paper reference

V. Pesic, R. J. Williams (2016). Dynamic Scheduling for Parallel Server Systems in Heavy Traffic: Graphical Structure, Decoupled Workload Matrix and Some Sufficient Conditions for Solvability of the Brownian Control Problem. *Stochastic Systems*. [DOI](https://doi.org/10.1287/14-SSY163) · [PDF](paper.pdf)
<!-- benchmark:paper-citation:end -->


<!-- empirical-data-new20-v1 -->
## Empirical case

[Inspect observed inputs, assumptions, solution and independent verification](empirical_data/empirical_01/README.md)
