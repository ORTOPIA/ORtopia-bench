# Discounted feed-forward reflected Brownian motion input control with linear costs

[简体中文](README.md) · [English](README.en.md)

**P0530** · III-06

An operator decides how much discretionary input to admit at each buffer of a feed-forward network. Adjusting the drift of the reflected Brownian model balances congestion costs against the cost of controlling arrivals.

Source paper · *Drift Control of High-Dimensional Reflected Brownian Motion: A Computational Method Based on Neural Networks*. Stochastic Systems, 2025. [DOI](https://doi.org/10.1287/stsy.2023.0044)

## Problem statement

[Setting and assumptions](problem_description/model_details.md) · [Statement with notation](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md)

<!-- scenario-figure:start -->
## Scenario

![Admission decisions affect buffer congestion and costs in a feed-forward queueing network.](assets/scene_en.webp)

Admission decisions affect buffer congestion and costs in a feed-forward queueing network.
<!-- scenario-figure:end -->

## Instances and reference solutions

The numerical model has a finite horizon and a finite set of controls and shock outcomes. Its feedback decisions and discounted costs are checked by an independent Bellman recursion.

| Scale | Instances | Variables | Constraints |
|---|---:|---:|---:|
| Small | 3 | 189 | 126–168 |
| Medium | 4 | 11,461 | 11,304 |
| Large | 3 | 1,595,581 | 1,593,774 |

The table gives scalar counts in the published instance formulation before computational elimination. Algorithms may reconstruct decisions from a compressed representation.

[Instance index](data_instances/instances_manifest.json) · [Generator](generator.py) · [Solver](solver_code/solver.py) · [Reference verifier](solver_code/check_feasibility.py)

[Associated empirical case and its evidence](../../../docs/real-data/iii-iv-2026-12-01/III-06/README.md)

## Mathematical model

[Complete LaTeX source](mathematical_model.tex)

![Mathematical model, page 1](assets/mathematical_model/page-01.svg)

![Mathematical model, page 2](assets/mathematical_model/page-02.svg)

![Mathematical model, page 3](assets/mathematical_model/page-03.svg)

![Mathematical model, page 4](assets/mathematical_model/page-04.svg)
