# Exact uniform value of an ergodic blind stochastic game

[简体中文](README.md) · [English](README.en.md)

**P0538** · IV-05

Two players choose actions in a zero-sum game without observing the underlying state. The paper studies how attainable long-run average payoffs depend on what the players can learn from public actions.

Source paper · *Uniform Value and Decidability in Ergodic Blind Stochastic Games*. Mathematics of Operations Research, 2026. [DOI](https://doi.org/10.1287/moor.2024.0839)

## Problem statement

[Setting and assumptions](problem_description/model_details.md) · [Statement with notation](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md)

<!-- scenario-figure:start -->
## Scenario

![The players choose actions using the public action history while the underlying state remains hidden.](assets/scene_en.webp)

The players choose actions using the public action history while the underlying state remains hidden.
<!-- scenario-figure:end -->

## Instances and reference solutions

The finite-horizon instances contain exact mixed strategies whose saddle-point conditions are checked by backward recursion. A separate bias-function argument supplies bounds on the infinite-horizon uniform value.

| Scale | Instances | Variables | Constraints |
|---|---:|---:|---:|
| Small | 3 | 1,295 | 518 |
| Medium | 4 | 46,655 | 18,662 |
| Large | 3 | 10,077,695 | 4,031,078 |

The table gives scalar counts in the published instance formulation before computational elimination. Algorithms may reconstruct decisions from a compressed representation.

[Instance index](data_instances/instances_manifest.json) · [Generator](generator.py) · [Solver](solver_code/solver.py) · [Reference verifier](solver_code/check_feasibility.py)

[Associated empirical case and its evidence](../../../docs/real-data/iii-iv-2026-12-01/IV-05/README.md)

## Mathematical model

[Complete LaTeX source](mathematical_model.tex)

![Mathematical model, page 1](assets/mathematical_model/page-01.svg)

![Mathematical model, page 2](assets/mathematical_model/page-02.svg)

![Mathematical model, page 3](assets/mathematical_model/page-03.svg)

![Mathematical model, page 4](assets/mathematical_model/page-04.svg)
