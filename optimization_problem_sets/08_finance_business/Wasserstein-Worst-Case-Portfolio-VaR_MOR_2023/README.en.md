# Gaussian worst-case value-at-risk

[简体中文](README.md) · [English](README.en.md)

**P0533** · III-09

For a fixed portfolio, estimate the greatest value-at-risk attainable within a Wasserstein ball around a nominal Gaussian return distribution. The confidence level and transportation budget are given.

Source paper · *Distributionally Robust Stochastic Optimization with Wasserstein Distance*. Mathematics of Operations Research, 2023. [DOI](https://doi.org/10.1287/moor.2022.1275)

## Problem statement

[Setting and assumptions](problem_description/model_details.md) · [Statement with notation](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md)

<!-- scenario-figure:start -->
## Scenario

![Portfolio value-at-risk is assessed over a Wasserstein neighborhood of the nominal Gaussian return distribution.](assets/scene_en.webp)

Portfolio value-at-risk is assessed over a Wasserstein neighborhood of the nominal Gaussian return distribution.
<!-- scenario-figure:end -->

## Instances and reference solutions

The ten numerical certificates concern discrete transport models. An exact transportation-budget argument excludes all thresholds higher than the reported optimum. A separate root calculation concerns the Gaussian formulation.

| Scale | Instances | Variables | Constraints |
|---|---:|---:|---:|
| Small | 3 | 112–137 | 112–137 |
| Medium | 4 | 10,017–10,033 | 10,017–10,033 |
| Large | 3 | 1,000,012–1,000,032 | 1,000,012–1,000,032 |

The table gives scalar counts in the published instance formulation before computational elimination. Algorithms may reconstruct decisions from a compressed representation.

[Instance index](data_instances/instances_manifest.json) · [Generator](generator.py) · [Solver](solver_code/solver.py) · [Reference verifier](solver_code/check_feasibility.py)

[Associated empirical case and its evidence](../../../docs/real-data/iii-iv-2026-12-01/III-09/README.md)

## Mathematical model

[Complete LaTeX source](mathematical_model.tex)

![Mathematical model, page 1](assets/mathematical_model/page-01.svg)

![Mathematical model, page 2](assets/mathematical_model/page-02.svg)

![Mathematical model, page 3](assets/mathematical_model/page-03.svg)
