# Optimal Contract to Induce Continued Effort

[简体中文](README.md) · [English](README.en.md)

<a id="english"></a>

**P0513** · Finance and Business

Promised utility and incentive payments for continued effort

## Business setting

A risk-neutral principal earns revenue whenever an observable event arrives. A risk-neutral agent can increase the arrival intensity by exerting costly effort. The principal observes arrival times and cannot observe effort directly. Before the collaboration begins, the principal commits to a payment rule and a termination rule. The objective is to make continued full effort optimal for the agent and to maximize the principal’s expected discounted payoff. After termination, the principal continues to receive revenue from arrivals at the baseline rate.

<!-- scenario-figure:start -->
![Promised utility and incentive payments for continued effort](assets/scene_en.png)

Promised utility and incentive payments for continued effort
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

Optimal payoff in the original continuous model.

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

Cross-multiplied assumption (2) on the integer slice, with positive rate difference.
[Source formula](mathematical_model.tex#L31-L35) · [Row and witnesses](lean/Standard.lean)

Factor incentive compatibility through a common utility ceiling. Full-effort utility supplies a ceiling in the forward direction; transitivity eliminates it in the reverse direction, preserving the same contract and post-termination baseline payoff.

The class of predictable efforts, effort-contingent utilities and the expected-payoff functional are supplied. The optimal score dynamics for equal or unequal discount rates are outside this proof.

[L14–25](mathematical_model.tex#L14-L25), [L32–45](mathematical_model.tex#L32-L45) · [Reformulation](lean/ReformulationCheck.lean) · [Equivalence judgement](lean/Judgement.lean)

From the repository root:
~~~sh
python lean/check.py --problem P0513
~~~

<!-- benchmark:paper-citation:start -->
## Paper reference

Peng Sun, Feng Tian (2018). Optimal Contract to Induce Continued Effort. *Management Science*. [DOI](https://doi.org/10.1287/mnsc.2017.2826) · [PDF](paper.pdf)
<!-- benchmark:paper-citation:end -->
