# Unrestricted distorted transport for Example 2

[简体中文](README.md) · [English](README.en.md)

**P0532** · III-08

Example 2 fixes two uniform marginal laws and a distortion of the tail probabilities. The decision is the joint distribution of the pair, chosen to minimize the distorted expectation of their sum.

Source paper · *Distorted Optimal Transport*. Mathematics of Operations Research, 2026. [DOI](https://doi.org/10.1287/moor.2024.0591)

## Problem statement

[Setting and assumptions](problem_description/model_details.md) · [Statement with notation](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md)

<!-- scenario-figure:start -->
## Scenario

![Different couplings of two uniform marginals change the distorted expectation of their sum.](assets/scene_en.webp)

Different couplings of two uniform marginals change the distorted expectation of their sum.
<!-- scenario-figure:end -->

## Instances and reference solutions

All ten generated transport problems carry optimality certificates for their discrete marginals. The first small instance also reports the analytical global optimum of the original continuous Example 2. The remaining nine instances use two-row discrete marginals.

| Scale | Instances | Variables | Constraints |
|---|---:|---:|---:|
| Small | 3 | 200–2,704 | 101–103 |
| Medium | 4 | 20,064–20,304 | 10,033–10,153 |
| Large | 3 | 2,000,336–2,000,744 | 1,000,169–1,000,373 |

The table gives scalar counts in the published instance formulation before computational elimination. Algorithms may reconstruct decisions from a compressed representation.

[Instance index](data_instances/instances_manifest.json) · [Generator](generator.py) · [Solver](solver_code/solver.py) · [Reference verifier](solver_code/check_feasibility.py)

[Associated empirical case and its evidence](../../../docs/real-data/iii-iv-2026-12-01/III-08/README.md)

## Mathematical model

[Complete LaTeX source](mathematical_model.tex)

![Mathematical model, page 1](assets/mathematical_model/page-01.svg)

![Mathematical model, page 2](assets/mathematical_model/page-02.svg)
