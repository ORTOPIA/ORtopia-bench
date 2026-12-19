# Joint bidirectional AB-type loop-corridor design

[简体中文](README.md) · [English](README.en.md)

**P0529** · III-05 · Public Transit and Shared Mobility

Given spatially varying origin–destination demand on a loop, choose the number of services and their headways in each direction, together with stop spacing and the pattern of stops served.

Source paper · *Planning skip-stop transit service under heterogeneous demands*. Transportation Research Part B: Methodological, 2021. [DOI](https://doi.org/10.1016/j.trb.2021.06.008)

## Problem statement

[Setting and assumptions](problem_description/model_details.md) · [Statement with notation](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md)

<!-- scenario-figure:start -->
## Scenario

![Services in both directions share stops on a loop, with routes and skip-stop patterns chosen for each direction.](assets/scene_en.webp)

Services in both directions share stops on a loop, with routes and skip-stop patterns chosen for each direction.
<!-- scenario-figure:end -->

## Instances and reference solutions

The finite instances discretize the spatial demand and the local design menus. Exact integer comparisons select the best direction-wide settings and local strip designs for the generated model.

| Scale | Instances | Variables | Constraints |
|---|---:|---:|---:|
| Small | 3 | 388 | 256 |
| Medium | 4 | 30,052 | 20,032 |
| Large | 3 | 3,000,004 | 2,000,000 |

The table gives scalar counts in the published instance formulation before computational elimination. Algorithms may reconstruct decisions from a compressed representation.

[Instance index](data_instances/instances_manifest.json) · [Generator](generator.py) · [Solver](solver_code/solver.py) · [Reference verifier](solver_code/check_feasibility.py)

[Associated empirical case and its evidence](../../../docs/real-data/iii-iv-2026-12-01/III-05/README.md)

## Mathematical model

[Complete LaTeX source](mathematical_model.tex)

![Mathematical model, page 1](assets/mathematical_model/page-01.svg)

![Mathematical model, page 2](assets/mathematical_model/page-02.svg)

![Mathematical model, page 3](assets/mathematical_model/page-03.svg)

![Mathematical model, page 4](assets/mathematical_model/page-04.svg)

![Mathematical model, page 5](assets/mathematical_model/page-05.svg)
