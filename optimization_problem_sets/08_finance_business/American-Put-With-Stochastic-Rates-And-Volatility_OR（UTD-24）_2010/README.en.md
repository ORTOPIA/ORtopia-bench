# Nonanticipative American put with observed variance and stochastic rates

[简体中文](README.md) · [English](README.en.md)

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

## Instances and reference solutions

Backward induction produces an exercise policy for the finite price, volatility and rate states in each instance. A verifier compares exercise and continuation at each state.

| Scale | Instances | Variables | Constraints |
|---|---:|---:|---:|
| Small | 3 | 89,992 | 88,201 |
| Medium | 4 | 359,965 | 352,801 |
| Large | 3 | 1,439,857 | 1,411,201 |

The table gives scalar counts in the published instance formulation before computational elimination. Algorithms may reconstruct decisions from a compressed representation.

[Instance index](data_instances/instances_manifest.json) · [Generator](generator.py) · [Solver](solver_code/solver.py) · [Reference verifier](solver_code/check_feasibility.py)

[Associated empirical case and its evidence](../../../docs/real-data/iii-iv-2026-12-01/III-10/README.md)

## Mathematical model

[Complete LaTeX source](mathematical_model.tex)

![Mathematical model, page 1](assets/mathematical_model/page-01.svg)

![Mathematical model, page 2](assets/mathematical_model/page-02.svg)

![Mathematical model, page 3](assets/mathematical_model/page-03.svg)

![Mathematical model, page 4](assets/mathematical_model/page-04.svg)
