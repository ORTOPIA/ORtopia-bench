# Stochastic on-time arrival problem in transit networks

[简体中文](README.md) · [English](README.en.md)

<a id="english"></a>

**P0503** · Public Transit and Shared Mobility

Wait-or-board decisions to maximize the probability of arriving on time

## Business setting

A passenger travels through a layered transit network. At each transfer two lines serve the station. The first line arrives earlier, yet taking it can bring a longer ride or a different next station. The passenger observes the current arrival and may board or wait for the other line. The objective is to maximize the probability of reaching the single destination station by the deadline.

<!-- scenario-figure:start -->
![Wait-or-board decisions to maximize the probability of arriving on time](assets/scene_en.png)

Wait-or-board decisions to maximize the probability of arriving on time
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

Optimal probability of arrival by the deadline.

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

Integer-minute slice of the reachable time domain at a station: remaining budget and elapsed wait are both nonnegative.
[Source formula](mathematical_model.tex#L20-L21) · [Row and witnesses](lean/Standard.lean)

For the registered two-line family with four total waiting-plus-riding times per line, use integer numerators over a common power of 32. Bellman maximization is equivalent to two upper rows tight at a deterministically selected action and preserves the origin value. The joint judgement retains every selected line, including tie choices, the complete value table and the origin numerator.

Starts from the specified nominal-time recurrence on a valid layered network. The continuous-jitter bound and reduction from continuous clocks to that recurrence are not reproved here.

[L81–109](mathematical_model.tex#L81-L109) · [Reformulation](lean/ReformulationCheck.lean) · [Equivalence judgement](lean/Judgement.lean)

From the repository root:
~~~sh
python lean/check.py --problem P0503
~~~

<!-- benchmark:paper-citation:start -->
## Paper reference

Yang Liu, Sebastien Blandin, Samitha Samaranayake (2019). Stochastic on-time arrival problem in transit networks. *Transportation Research Part B: Methodological*. [DOI](https://doi.org/10.1016/j.trb.2018.11.013) · [PDF](paper.pdf)
<!-- benchmark:paper-citation:end -->
