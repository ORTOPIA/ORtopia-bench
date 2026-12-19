# Punish Underperformance with Suspension: Optimal Dynamic Contracts in the Presence of Switching Cost

[简体中文](README.md) · [English](README.en.md)

<a id="english"></a>

**P0512** · Finance and Business

Dynamic contracts with suspension, restart and switching costs

## Business setting

A risk-neutral principal earns revenue whenever a Poisson arrival occurs. A risk-neutral agent can raise the arrival rate by exerting costly effort. The principal observes arrivals and whether work has been suspended or resumed. Effort is private, so the contract must give the agent a reason to exert it whenever work is directed. Suspension can provide an incentive by delaying future payments. It also reduces the arrival rate, and resuming work incurs a setup cost.

<!-- scenario-figure:start -->
![Dynamic contracts with suspension, restart and switching costs](assets/scene_en.png)

Dynamic contracts with suspension, restart and switching costs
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

Payoff of the feasible contract in the original model.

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

Pointwise limited liability: an integer flow rate covers effort cost in working mode; suspended mode is encoded by zero.
[Source formula](mathematical_model.tex#L45-L54) · [Row and witnesses](lean/Standard.lean)

Replace the four-cell switching-fee table by a charge exactly on suspended-to-working transitions, while combining working-mode reimbursement and incentive bounds. Equal fee streams preserve attainable contract payoffs in both directions.

The time/history index includes the initial start. Switching-process admissibility, intensity integrability, promise dynamics and the discounted expectation of operating and transfer streams are shared inputs.

[L10–28](mathematical_model.tex#L10-L28), [L44–63](mathematical_model.tex#L44-L63), [L116–141](mathematical_model.tex#L116-L141) · [Reformulation](lean/ReformulationCheck.lean) · [Equivalence judgement](lean/Judgement.lean)

From the repository root:
~~~sh
python lean/check.py --problem P0512
~~~

<!-- benchmark:paper-citation:start -->
## Paper reference

Ping Cao, Peng Sun, Feng Tian (2024). Punish Underperformance with Suspension: Optimal Dynamic Contracts in the Presence of Switching Cost. *Management Science*. [DOI](https://doi.org/10.1287/mnsc.2023.4845) · [PDF](paper.pdf)
<!-- benchmark:paper-citation:end -->


## Empirical instance

[Data provenance, calibrated inputs, solution and independent verification](empirical_data/empirical_01/README.md)
