# Nonanticipative American put with observed variance and stochastic rates

**English** · [简体中文](README.zh-CN.md)

**P0534** · III-10

The option holder decides when to exercise using only the price, volatility and interest-rate information available at the decision time. The objective is the expected discounted exercise payoff.

Source paper · *Information Relaxations and Duality in Stochastic Dynamic Programs*. Operations Research, 2010. [DOI](https://doi.org/10.1287/opre.1090.0796)

## Problem statement

[Setting and assumptions](problem_description/model_details.md) · [Statement with notation](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md)

<!-- scenario-figure:start -->
## Scenario

![An American put holder chooses whether to exercise or wait using observed prices, volatility and interest rates.](assets/scene_en.webp)

An American put holder chooses whether to exercise or wait using observed prices, volatility and interest rates.
<!-- scenario-figure:end -->

## Decisions

Choose when to exercise on the supplied date grid. Decisions on paths with identical observed histories must agree. Maximize expected discounted payoff.

[Instance index](data_instances) · [Generator](generator.py) · [Solver](solver_code/solver.py) · [Reference verifier](solver_code/check_feasibility.py) · [Solution template](solution_template.json)

Run `python generator.py --case I001 --out regenerated` in this directory to reconstruct the released small instance. Use `I004` for medium and `I008` for large.

[Associated empirical case and its evidence](../../../docs/real-data/iii-iv-2026-12-01/III-10/README.md)

## Mathematical model

[Complete LaTeX source](mathematical_model.tex)

![Mathematical model, page 1](assets/mathematical_model/page-01.svg)

![Mathematical model, page 2](assets/mathematical_model/page-02.svg)

![Mathematical model, page 3](assets/mathematical_model/page-03.svg)
