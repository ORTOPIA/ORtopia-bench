# Infinite-horizon discounted partially observable Markov decision problem with square utility

[简体中文](README.md) · [English](README.en.md)

**P0541** · IV-08

The controller observes signals but cannot directly observe the hidden state or accumulated cost. It chooses actions to minimize the expected utility of discounted cumulative cost.

Source paper · *Partially Observable Risk-Sensitive Markov Decision Processes*. Mathematics of Operations Research, 2017. [DOI](https://doi.org/10.1287/moor.2016.0844)

## Problem statement

[Setting and assumptions](problem_description/model_details.md) · [Statement with notation](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md)

<!-- scenario-figure:start -->
## Scenario

![The controller observes signals but cannot directly track the hidden state or accumulated cost.](assets/scene_en.webp)

The controller observes signals but cannot directly track the hidden state or accumulated cost.
<!-- scenario-figure:end -->

## Instances and reference solutions

The generated finite-horizon instances use quadratic utility. Integer backward induction selects an optimal policy, and a second calculation checks its moments. Extending the policy gives a bound for the infinite horizon.

| Scale | Instances | Variables | Constraints |
|---|---:|---:|---:|
| Small | 3 | 242 | 161 |
| Medium | 4 | 112,347 | 42,130 |
| Large | 3 | 3,333,333 | 1,333,333 |

The table gives scalar counts in the published instance formulation before computational elimination. Algorithms may reconstruct decisions from a compressed representation.

[Instance index](data_instances/instances_manifest.json) · [Generator](generator.py) · [Solver](solver_code/solver.py) · [Reference verifier](solver_code/check_feasibility.py)

[Associated empirical case and its evidence](../../../docs/real-data/iii-iv-2026-12-01/IV-08/README.md)

## Mathematical model

[Complete LaTeX source](mathematical_model.tex)

![Mathematical model, page 1](assets/mathematical_model/page-01.svg)

![Mathematical model, page 2](assets/mathematical_model/page-02.svg)

![Mathematical model, page 3](assets/mathematical_model/page-03.svg)

![Mathematical model, page 4](assets/mathematical_model/page-04.svg)

![Mathematical model, page 5](assets/mathematical_model/page-05.svg)

![Mathematical model, page 6](assets/mathematical_model/page-06.svg)
