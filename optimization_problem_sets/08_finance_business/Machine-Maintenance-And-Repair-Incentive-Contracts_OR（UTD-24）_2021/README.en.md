# Optimal Contract for Machine Repair and Maintenance

[简体中文](README.md) · [English](README.en.md)

<a id="english"></a>

**P0511** · Finance and Business

Incentives for maintenance and repair across machine operating states

## Business setting

A principal earns revenue while a machine is up. The principal hires an agent to maintain the machine while it is up and repair it while it is down. Maintenance reduces the breakdown rate, and repair increases the recovery rate. The principal observes when the machine changes state. Only the agent observes its effort. The contract must therefore give the agent a reason to exert effort in both states at every time during collaboration. The agent can leave with an outside option of zero.

<!-- scenario-figure:start -->
![Incentives for maintenance and repair across machine operating states](assets/scene_en.png)

Incentives for maintenance and repair across machine operating states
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

Contract payoffs conditional on the machine starting up or down.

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

Up-state incentive constraint (7) with zero termination probability, on an integer promise and jump slice; the domain includes the post-jump participation bound.
[Source formula](mathematical_model.tex#L93-L99) · [Row and witnesses](lean/Standard.lean)

Split the universal participation and effort-deviation requirements into up- and down-state tests for the same contract. Two explicit payoff coordinates preserve the payoff for either specified initial state.

Predictability, promises, payment and termination process validity, and conditional expected profit retain their model interpretations. Optimal contract design is not derived, and the two starting states are not averaged.

[L7–31](mathematical_model.tex#L7-L31), [L66–76](mathematical_model.tex#L66-L76) · [Reformulation](lean/ReformulationCheck.lean) · [Equivalence judgement](lean/Judgement.lean)

From the repository root:
~~~sh
python lean/check.py --problem P0511
~~~

<!-- benchmark:paper-citation:start -->
## Paper reference

Feng Tian, Peng Sun, Izak Duenyas (2021). Optimal Contract for Machine Repair and Maintenance. *Operations Research*. [DOI](https://doi.org/10.1287/opre.2020.2018) · [PDF](paper.pdf)
<!-- benchmark:paper-citation:end -->


## Empirical instance

[Data provenance, calibrated inputs, solution and independent verification](empirical_data/empirical_01/README.md)
