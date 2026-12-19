# Sampling-based appointment scheduling

[简体中文](README.md) · [English](README.en.md)

**P0536** · IV-02

A scheduler sets appointment times in a given service order using historical duration samples. The service process can produce waiting for clients and idle or overtime costs for the provider.

Source paper · *Technical Note—A Sampling-Based Approach to Appointment Scheduling*. Operations Research, 2012. [DOI](https://doi.org/10.1287/opre.1120.1053)

## Problem statement

[Setting and assumptions](problem_description/model_details.md) · [Statement with notation](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md)

<!-- scenario-figure:start -->
## Scenario

![Uncertain service times can lead to waiting, idle time or overtime in an appointment schedule.](assets/scene_en.webp)

Uncertain service times can lead to waiting, idle time or overtime in an appointment schedule.
<!-- scenario-figure:end -->

## Instances and reference solutions

The sample-average convex piecewise-linear cost is minimized over integer schedules. The selected schedule is also evaluated under the complete specified mixture law. That second cost evaluation concerns the chosen schedule.

| Scale | Instances | Variables | Constraints |
|---|---:|---:|---:|
| Small | 3 | 162–288 | 158–282 |
| Medium | 4 | 14,992–16,621 | 14,983–16,609 |
| Large | 3 | 1,461,499–1,555,166 | 1,461,482–1,555,148 |

The table gives scalar counts in the published instance formulation before computational elimination. Algorithms may reconstruct decisions from a compressed representation.

[Instance index](data_instances/instances_manifest.json) · [Generator](generator.py) · [Solver](solver_code/solver.py) · [Reference verifier](solver_code/check_feasibility.py)

[Associated empirical case and its evidence](../../../docs/real-data/iii-iv-2026-12-01/IV-02/README.md)

## Mathematical model

[Complete LaTeX source](mathematical_model.tex)

![Mathematical model, page 1](assets/mathematical_model/page-01.svg)

![Mathematical model, page 2](assets/mathematical_model/page-02.svg)
