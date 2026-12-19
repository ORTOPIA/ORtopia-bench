# Single-vehicle dynamic traveling repairman problem

[简体中文](README.md) · [English](README.en.md)

**P0527** · III-03 · Freight and Delivery

Repair requests arrive over time at points in a planar region. A dispatcher chooses whom to visit next and where the vehicle should wait to minimize the long-run mean time from request to completion.

Source paper · *A Stochastic and Dynamic Vehicle Routing Problem in the Euclidean Plane*. Operations Research, 1991. [DOI](https://doi.org/10.1287/opre.39.4.601)

## Problem statement

[Setting and assumptions](problem_description/model_details.md) · [Statement with notation](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md)

<!-- scenario-figure:start -->
## Scenario

![One repair vehicle serves requests arriving at different locations and chooses where to wait between jobs.](assets/scene_en.webp)

One repair vehicle serves requests arriving at different locations and chooses where to wait between jobs.
<!-- scenario-figure:end -->

## Instances and reference solutions

The generated finite formulation releases requests in groups of three and evaluates the admissible routes over the specified location grid. Its optimal waiting-time cost is distinguished from the steady-state bounds for the original arrival process.

| Scale | Instances | Variables | Constraints |
|---|---:|---:|---:|
| Small | 3 | 720 | 156 |
| Medium | 4 | 117,600 | 20,776 |
| Large | 3 | 7,529,340 | 1,274,000 |

The table gives scalar counts in the published instance formulation before computational elimination. Algorithms may reconstruct decisions from a compressed representation.

[Instance index](data_instances/instances_manifest.json) · [Generator](generator.py) · [Solver](solver_code/solver.py) · [Reference verifier](solver_code/check_feasibility.py)

[Associated empirical case and its evidence](../../../docs/real-data/iii-iv-2026-12-01/III-03/README.md)

## Mathematical model

[Complete LaTeX source](mathematical_model.tex)

![Mathematical model, page 1](assets/mathematical_model/page-01.svg)

![Mathematical model, page 2](assets/mathematical_model/page-02.svg)
