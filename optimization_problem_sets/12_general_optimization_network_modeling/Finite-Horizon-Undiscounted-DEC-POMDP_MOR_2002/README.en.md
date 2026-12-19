# Finite-horizon undiscounted DEC-POMDP

[简体中文](README.md) · [English](README.en.md)

**P0539** · IV-06

Two agents share a team reward but receive different private observations. Each chooses its actions using its own observation history over a finite horizon, maximizing undiscounted expected team reward.

Source paper · *The Complexity of Decentralized Control of Markov Decision Processes*. Mathematics of Operations Research, 2002. [DOI](https://doi.org/10.1287/moor.27.4.819.297)

## Problem statement

[Setting and assumptions](problem_description/model_details.md) · [Statement with notation](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md)

<!-- scenario-figure:start -->
## Scenario

![Two agents act on their own observation histories and share a team reward.](assets/scene_en.webp)

Two agents act on their own observation histories and share a team reward.
<!-- scenario-figure:end -->

## Instances and reference solutions

The exact forward value of each generated decentralized policy meets a certified upper bound obtained by pooling information. This equality proves optimality for the original finite-horizon information structure on those inputs.

| Scale | Instances | Variables | Constraints |
|---|---:|---:|---:|
| Small | 3 | 252 | 126 |
| Medium | 4 | 32,764 | 16,382 |
| Large | 3 | 2,097,148 | 1,048,574 |

The table gives scalar counts in the published instance formulation before computational elimination. Algorithms may reconstruct decisions from a compressed representation.

[Instance index](data_instances/instances_manifest.json) · [Generator](generator.py) · [Solver](solver_code/solver.py) · [Reference verifier](solver_code/check_feasibility.py)

[Associated empirical case and its evidence](../../../docs/real-data/iii-iv-2026-12-01/IV-06/README.md)

## Mathematical model

[Complete LaTeX source](mathematical_model.tex)

![Mathematical model, page 1](assets/mathematical_model/page-01.svg)

![Mathematical model, page 2](assets/mathematical_model/page-02.svg)
