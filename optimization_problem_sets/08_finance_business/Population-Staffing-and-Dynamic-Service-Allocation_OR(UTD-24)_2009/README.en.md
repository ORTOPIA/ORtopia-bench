# Call center staffing and dynamic service allocation

**English** · [简体中文](README.zh-CN.md)

P0524 · Finance and Business

A call center chooses staffing for each skill pool before demand is known. During the shift, agents can switch among eligible classes while waiting customers may abandon their calls. The operator minimizes the cost of staffing the whole shift plus the expected cost of abandonment.

Achal Bassamboo and Assaf Zeevi, *On a Data-Driven Method for Staffing Large Call Centers*, Operations Research 57(3), 714–726 (2009). [Paper DOI](https://doi.org/10.1287/opre.1080.0602)

## Problem statements

The benchmark implements the population model in Sections 2–3. Each instance specifies the joint law of the arrival intensities. Staffing is fixed before demand materializes, and dispatch decisions use information observed up to the decision time. The paper also considers staffing based only on historical arrival timestamps. The model file describes both information settings.

- [Business setting](problem_description/model_details.md)
- [Symbolic statement](problem_description/with_symbols/problem_statement_symbolic.md)
- [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md)

## Mathematical model

Equations (1)–(4) specify the dynamics. Equations (5)–(8) define the cost and optimal value. [LaTeX source](mathematical_model.tex)

![Mathematical model, page 1](assets/mathematical_model/page-01.svg)
![Mathematical model, page 2](assets/mathematical_model/page-02.svg)

## Instance data

Each instance specifies the time horizon, the arrival law, service eligibility and costs. Choose staffing before demand is observed and allocate service using only the history available at each decision.

[Inputs](data_instances) · [Solution format](solution_template.json)

<!-- scenario-figure:start -->
## Scenario

![In the small-instance example, either skill pool can handle class A calls, while only pool 2 can handle class B calls. Callers of either class may abandon the queue while waiting.](assets/scene_en.png)

In the small-instance example, either skill pool can handle class A calls, while only pool 2 can handle class B calls. Callers of either class may abandon the queue while waiting.
<!-- scenario-figure:end -->

## Generation, solving and verification

Run the following commands from this problem directory to generate, solve and replay the small case. The checker reports a sample mean and confidence interval. The bounds refer to the population expectation.

```sh
python generator.py --case I001 --out generated
python solver_code/solver.py --case I001 --instances generated --out fresh-results
python solver_code/check_feasibility.py --instance-file generated/small/I001/instance.json --scale small --case I001 --solution fresh-results/small/I001/solution.json
```
