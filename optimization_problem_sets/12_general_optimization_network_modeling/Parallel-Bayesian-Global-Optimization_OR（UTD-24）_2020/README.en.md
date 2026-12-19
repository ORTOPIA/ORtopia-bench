# Parallel Bayesian Global Optimization of Expensive Functions

[简体中文](README.md) · [English](README.en.md)

**P0537** · IV-03

Choose a continuous design vector to minimize the true outcome of an expensive noiseless experiment. Several designs may be queried in parallel, with each query returning only its own observed response.

Source paper · *Parallel Bayesian Global Optimization of Expensive Functions*. Operations Research, 2020. [DOI](https://doi.org/10.1287/opre.2019.1966)

## Problem statement

[Setting and assumptions](problem_description/model_details.md) · [Statement with notation](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md)

<!-- scenario-figure:start -->
## Scenario

![Parallel experiments evaluate several designs at once, and the results guide the next choices.](assets/scene_en.webp)

Parallel experiments evaluate several designs at once, and the results guide the next choices.
<!-- scenario-figure:end -->

## Instances and reference solutions

The generated functions are affine in three features. Queries identify the coefficients, and an independent dual bound certifies the returned design over the full continuous domain of each generated test function.

| Scale | Instances | Variables | Constraints |
|---|---:|---:|---:|
| Small | 3 | 210–218 | 106–110 |
| Medium | 4 | 20,006–20,012 | 10,004–10,007 |
| Large | 3 | 2,000,006–2,000,008 | 1,000,004–1,000,005 |

The table gives scalar counts in the published instance formulation before computational elimination. Algorithms may reconstruct decisions from a compressed representation.

[Instance index](data_instances/instances_manifest.json) · [Generator](generator.py) · [Solver](solver_code/solver.py) · [Reference verifier](solver_code/check_feasibility.py)

[Associated empirical case and its evidence](../../../docs/real-data/iii-iv-2026-12-01/IV-03/README.md)

## Mathematical model

[Complete LaTeX source](mathematical_model.tex)

![Mathematical model, page 1](assets/mathematical_model/page-01.svg)

![Mathematical model, page 2](assets/mathematical_model/page-02.svg)
