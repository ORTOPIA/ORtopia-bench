# Dynamics of Contract Design with Screening

[简体中文](README.md) · [English](README.en.md)

<a id="english"></a>

**P0510** · Finance and Business

Long-run screening contracts under private types and hidden effort

## Business setting

A risk-neutral principal offers a manager two contracts at time zero. The manager privately knows her fixed type, which determines how much she values payment. She chooses a contract by reporting a type and subsequently chooses effort in private. The principal observes the report and a noisy output history. Each contract must therefore give its intended type a reason both to select it and to follow its effort recommendation. Designing a payment stream requires tracking two continuation utilities on the same public history. One belongs to the intended manager. The other, called the temptation value, belongs to the other type acting optimally on that stream.

<!-- scenario-figure:start -->
![Long-run screening contracts under private types and hidden effort](assets/scene_en.png)

Long-run screening contracts under private types and hidden effort
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

[LaTeX source](mathematical_model.tex)

The model appendix uses the midpoint between participation thresholds as a comparison wage in utility units. The ten published cases use a wage closer to the good type’s threshold and evaluate its infinite-horizon profit exactly.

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

Payoff under the original contract model.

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

Integer initial-utility comparison in the two-hire branch, conditional on credible contract pairs.
[Source formula](mathematical_model.tex#L25-L30) · [Row and witnesses](lean/Standard.lean)

Encode exclusion and joint hiring by a single menu with an optional bad-type offer. Both directions retain the actual contracts and participation and reporting constraints, with conditional profit for exclusion and probability-weighted profit for joint hiring.

Implementability, best-response utilities and type-specific expected profits are inputs from the underlying contracting problem. The proof certifies the menu reformulation and does not derive the Brownian boundary-value equations.

[L18–32](mathematical_model.tex#L18-L32), [L261–278](mathematical_model.tex#L261-L278), [L282–288](mathematical_model.tex#L282-L288) · [Reformulation](lean/ReformulationCheck.lean) · [Equivalence judgement](lean/Judgement.lean)

From the repository root:
~~~sh
python lean/check.py --problem P0510
~~~

<!-- benchmark:paper-citation:start -->
## Paper reference

Jakša Cvitanić, Xuhu Wan, Huali Yang (2013). Dynamics of Contract Design with Screening. *Management Science*. [DOI](https://doi.org/10.1287/mnsc.1120.1600) · [PDF](paper.pdf)
<!-- benchmark:paper-citation:end -->


## Empirical instance

[Data provenance, calibrated inputs, solution and independent verification](empirical_data/empirical_01/README.md)
