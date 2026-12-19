# Fixed-route feeder bus design without schedule coordination

[简体中文](README.md) · [English](README.en.md)

**P0528** · III-04 · Public Transit and Shared Mobility

A transit agency chooses feeder routes, stop spacing and direction-specific headways around a rail terminal. The design accounts for the spatial distribution of passengers and the combined costs of users and the operator.

Source paper · *Feeder bus service design under spatially heterogeneous demand*. Transportation Research Part A: Policy and Practice, 2024. [DOI](https://doi.org/10.1016/j.tra.2024.104214)

## Problem statement

[Setting and assumptions](problem_description/model_details.md) · [Statement with notation](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md)

<!-- scenario-figure:start -->
## Scenario

![Demand around a rail station guides feeder routes, stop spacing and headways.](assets/scene_en.webp)

Demand around a rail station guides feeder routes, stop spacing and headways.
<!-- scenario-figure:end -->

## Instances and reference solutions

The solver enumerates a finite strip-layout catalog and evaluates each admissible design using its analytical stop spacing and capacity bounds. The certificates apply to that catalog and its cell-level spacing model.

| Scale | Instances | Variables | Constraints |
|---|---:|---:|---:|
| Small | 3 | 1,260–1,562 | 640–792 |
| Medium | 4 | 20,331–21,420 | 10,206–10,752 |
| Large | 3 | 2,003,280–2,009,826 | 1,002,048–1,005,322 |

The table gives scalar counts in the published instance formulation before computational elimination. Algorithms may reconstruct decisions from a compressed representation.

[Instance index](data_instances/instances_manifest.json) · [Generator](generator.py) · [Solver](solver_code/solver.py) · [Reference verifier](solver_code/check_feasibility.py)

[Associated empirical case and its evidence](../../../docs/real-data/iii-iv-2026-12-01/III-04/README.md)

## Mathematical model

[Complete LaTeX source](mathematical_model.tex)

![Mathematical model, page 1](assets/mathematical_model/page-01.svg)

![Mathematical model, page 2](assets/mathematical_model/page-02.svg)

![Mathematical model, page 3](assets/mathematical_model/page-03.svg)

![Mathematical model, page 4](assets/mathematical_model/page-04.svg)

![Mathematical model, page 5](assets/mathematical_model/page-05.svg)

![Mathematical model, page 6](assets/mathematical_model/page-06.svg)
