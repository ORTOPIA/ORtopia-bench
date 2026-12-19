# Undiscounted infinite-horizon partially observable total-cost Markov decision process

[简体中文](README.md) · [English](README.en.md)

**P0540** · IV-07

A controller sees observations but must choose actions without access to the full state. The source criterion is expected total cost over an infinite horizon without discounting.

Source paper · *Partially Observable Total-Cost Markov Decision Processes with Weakly Continuous Transition Probabilities*. Mathematics of Operations Research, 2016. [DOI](https://doi.org/10.1287/moor.2015.0746)

## Problem statement

[Setting and assumptions](problem_description/model_details.md) · [Statement with notation](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md)

<!-- scenario-figure:start -->
## Scenario

![The decision maker selects actions from observed signals to reduce long-run total cost.](assets/scene_en.webp)

The decision maker selects actions from observed signals to reduce long-run total cost.
<!-- scenario-figure:end -->

## Instances and reference solutions

The finite observation-tree model is solved by rational backward induction. For these same inputs, the solution also records an infinite-horizon policy and its exact value, with a Bellman optimality check under the specified survival contraction.

| Scale | Instances | Variables | Constraints |
|---|---:|---:|---:|
| Small | 3 | 129 | 258 |
| Medium | 4 | 90,484 | 271,452 |
| Large | 3 | 16,842,105 | 67,368,420 |

The table gives scalar counts in the published instance formulation before computational elimination. Algorithms may reconstruct decisions from a compressed representation.

[Instance index](data_instances/instances_manifest.json) · [Generator](generator.py) · [Solver](solver_code/solver.py) · [Reference verifier](solver_code/check_feasibility.py)

[Associated empirical case and its evidence](../../../docs/real-data/iii-iv-2026-12-01/IV-07/README.md)

## Mathematical model

[Complete LaTeX source](mathematical_model.tex)

![Mathematical model, page 1](assets/mathematical_model/page-01.svg)

![Mathematical model, page 2](assets/mathematical_model/page-02.svg)

![Mathematical model, page 3](assets/mathematical_model/page-03.svg)
