# Single-period data-driven newsvendor under true expected cost

[简体中文](README.md) · [English](README.en.md)

**P0535** · IV-01 · Warehousing and Supply Chain Planning

A seller orders a perishable product before demand is realized. Historical samples inform the order quantity. Expected underage and overage costs in the population define the source objective.

Source paper · *The Data-Driven Newsvendor Problem: New Bounds and Insights*. Operations Research, 2015. [DOI](https://doi.org/10.1287/opre.2015.1422)

## Problem statement

[Setting and assumptions](problem_description/model_details.md) · [Statement with notation](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md)

<!-- scenario-figure:start -->
## Scenario

![The seller uses demand samples to balance shortage and leftover costs in a single order.](assets/scene_en.webp)

The seller uses demand samples to balance shortage and leftover costs in a single order.
<!-- scenario-figure:end -->

## Instances and reference solutions

Sample ranks and a convex subgradient condition certify optimality for the sample-average objective. The population cost of the order is reported separately.

| Scale | Instances | Variables | Constraints |
|---|---:|---:|---:|
| Small | 3 | 126 | 250 |
| Medium | 4 | 10,999–11,001 | 21,996–22,000 |
| Large | 3 | 1,091,414–1,091,774 | 2,182,826–2,183,546 |

The table gives scalar counts in the published instance formulation before computational elimination. Algorithms may reconstruct decisions from a compressed representation.

[Instance index](data_instances/instances_manifest.json) · [Generator](generator.py) · [Solver](solver_code/solver.py) · [Reference verifier](solver_code/check_feasibility.py)

[Associated empirical case and its evidence](../../../docs/real-data/iii-iv-2026-12-01/IV-01/README.md)

## Mathematical model

[Complete LaTeX source](mathematical_model.tex)

![Mathematical model, page 1](assets/mathematical_model/page-01.svg)

![Mathematical model, page 2](assets/mathematical_model/page-02.svg)
