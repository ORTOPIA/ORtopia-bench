# Stochastic ship refueling dynamic program

[简体中文](README.md) · [English](README.en.md)

**P0525** · III-01

A ship follows a fixed sequence of ports. At each call, the operator chooses how much fuel to purchase after observing the current price and fuel remaining. The objective is to minimize expected expenditure while satisfying tank and voyage requirements.

Source paper · *Dynamic programming for optimal ship refueling decision*. Transportation Research Part E: Logistics and Transportation Review, 2017. [DOI](https://doi.org/10.1016/j.tre.2016.12.013)

## Problem statement

[Setting and assumptions](problem_description/model_details.md) · [Statement with notation](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md)

<!-- scenario-figure:start -->
## Scenario

![At each port, the operator chooses how much fuel to buy given the price and fuel remaining.](assets/scene_en.webp)

At each port, the operator chooses how much fuel to buy given the price and fuel remaining.
<!-- scenario-figure:end -->

## Instances and reference solutions

The travel-consumption increments place the breakpoints of the continuous fuel value function on a known grid. Exact dynamic programming and an independent minimum-over-feasible-purchases calculation agree on the original optimum for all ten inputs.

| Scale | Instances | Variables | Constraints |
|---|---:|---:|---:|
| Small | 3 | 7,217–14,417 | 1,534,777–6,117,687 |
| Medium | 4 | 16,237–32,437 | 3,476,597–13,859,057 |
| Large | 3 | 1,008,225 | 2,160,814,465–2,160,831,891 |

The table gives scalar counts in the published instance formulation before computational elimination. Algorithms may reconstruct decisions from a compressed representation.

[Instance index](data_instances/instances_manifest.json) · [Generator](generator.py) · [Solver](solver_code/solver.py) · [Reference verifier](solver_code/check_feasibility.py)

[Associated empirical case and its evidence](../../../docs/real-data/iii-iv-2026-12-01/III-01/README.md)

## Mathematical model

[Complete LaTeX source](mathematical_model.tex)

![Mathematical model, page 1](assets/mathematical_model/page-01.svg)

![Mathematical model, page 2](assets/mathematical_model/page-02.svg)
