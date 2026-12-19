# Integer semidefinite optimization with rank at most one

[简体中文](README.md) · [English](README.en.md)

**P0543** · IV-10

Fit an integer positive semidefinite matrix of rank at most one to given linear measurements, minimizing the weighted squared residual on the designated output coordinates.

Source paper · *Mixed-Projection Conic Optimization: A New Paradigm for Modeling Rank Constraints*. Operations Research, 2022. [DOI](https://doi.org/10.1287/opre.2021.2182)

## Problem statement

[Setting and assumptions](problem_description/model_details.md) · [Statement with notation](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md)

<!-- scenario-figure:start -->
## Scenario

![An integer positive semidefinite matrix of rank at most one is fitted to linear measurements using weighted residuals.](assets/scene_en.webp)

An integer positive semidefinite matrix of rank at most one is fitted to linear measurements using weighted residuals.
<!-- scenario-figure:end -->

## Instances and reference solutions

On these inputs, the measurements fix factor magnitudes and relative signs on a tree. The optimizer resolves the remaining cycle signs, and an independent check reconstructs the original matrix and verifies its measurements and minimum residual.

| Scale | Instances | Variables | Constraints |
|---|---:|---:|---:|
| Small | 3 | 2,016–2,145 | 117 |
| Medium | 4 | 14,566,503–16,362,060 | 10,010–10,023 |
| Large | 3 | 148,766,851,311–180,002,100,006 | 1,000,005–1,000,021 |

The table gives scalar counts in the published instance formulation before computational elimination. Algorithms may reconstruct decisions from a compressed representation.

[Instance index](data_instances/instances_manifest.json) · [Generator](generator.py) · [Solver](solver_code/solver.py) · [Reference verifier](solver_code/check_feasibility.py)

[Associated empirical case and its evidence](../../../docs/real-data/iii-iv-2026-12-01/IV-10/README.md)

## Mathematical model

[Complete LaTeX source](mathematical_model.tex)

![Mathematical model, page 1](assets/mathematical_model/page-01.svg)

![Mathematical model, page 2](assets/mathematical_model/page-02.svg)
