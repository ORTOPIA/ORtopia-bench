# Efficient Resource Allocation Contracts to Reduce Adverse Events

[简体中文](README.md) · [English](README.en.md)

<a id="english"></a>

**P0508** · Finance and Business

Event-responsive traffic allocation and incentive payments

## Business setting

A platform allocates a continuous flow of online visits among providers. Each visit generates revenue for the platform and its recipient. An adverse event at a provider costs the platform more when that provider receives a larger share of traffic. A provider can reduce the frequency of events by exerting effort, but the platform observes only the events. It can reward effort through future traffic allocations and monetary payments contingent on the observed history.

<!-- scenario-figure:start -->
![Event-responsive traffic allocation and incentive payments](assets/scene_en.png)

Event-responsive traffic allocation and incentive payments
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

Attainable optimal payoff in the original model.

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

One agent’s diagonal utility loss must cover its incentive threshold times traffic share, at integer-valued shares and rates.
[Source formula](mathematical_model.tex#L22-L24) · [Row and witnesses](lean/Standard.lean)

Fix the traffic allocation, payments, full effort and promise path. Replace each signed loss Hᵢⱼ by kᵢⱼ = Wᵢ⁻ − Hᵢⱼ before the separate instantaneous payment. A componentwise round trip restores the entire kernel, exchanging its jump upper bound with nonnegativity while preserving incentives, cross-agent effects and profit.

Scalar subtraction and ordering must satisfy the two stated real-arithmetic laws. Predictability, initial utilities, promise keeping and the discounted transfer integral retain their supplied interpretations.

[L12–30](mathematical_model.tex#L12-L30), [L41–48](mathematical_model.tex#L41-L48), [L52–60](mathematical_model.tex#L52-L60) · [Reformulation](lean/ReformulationCheck.lean) · [Equivalence judgement](lean/Judgement.lean)

From the repository root:
~~~sh
python lean/check.py --problem P0508
~~~

<!-- benchmark:paper-citation:start -->
## Paper reference

Yong Liang, Peng Sun, Runyu Tang, Chong Zhang (2023). Efficient Resource Allocation Contracts to Reduce Adverse Events. *Operations Research*. [DOI](https://doi.org/10.1287/opre.2022.2322) · [PDF](paper.pdf)
<!-- benchmark:paper-citation:end -->
