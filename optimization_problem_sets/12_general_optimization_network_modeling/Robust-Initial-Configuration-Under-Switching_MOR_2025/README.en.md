# Robust-to-Dynamics Optimization

[简体中文](README.md) · [English](README.en.md)

**P0542** · IV-09

Choose an initial allocation that maximizes its share in a designated production state while satisfying safety constraints at every future time under every admissible switching sequence.

Source paper · *Robust-to-Dynamics Optimization*. Mathematics of Operations Research, 2025. [DOI](https://doi.org/10.1287/moor.2023.0116)

## Problem statement

[Setting and assumptions](problem_description/model_details.md) · [Statement with notation](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md)

<!-- scenario-figure:start -->
## Scenario

![The initial configuration must remain safe under every allowed sequence of switching dynamics.](assets/scene_en.webp)

The initial configuration must remain safe under every allowed sequence of switching dynamics.
<!-- scenario-figure:end -->

## Instances and reference solutions

A common invariant set establishes safety for both switching modes. A dual certificate for the allocation decision then matches the objective of the reconstructed original solution.

| Scale | Instances | Variables | Constraints |
|---|---:|---:|---:|
| Small | 3 | 104–118 | 207–235 |
| Medium | 4 | 10,006–10,012 | 20,011–20,023 |
| Large | 3 | 1,000,002–1,000,017 | 2,000,003–2,000,033 |

The table gives scalar counts in the published instance formulation before computational elimination. Algorithms may reconstruct decisions from a compressed representation.

[Instance index](data_instances/instances_manifest.json) · [Generator](generator.py) · [Solver](solver_code/solver.py) · [Reference verifier](solver_code/check_feasibility.py)

[Associated empirical case and its evidence](../../../docs/real-data/iii-iv-2026-12-01/IV-09/README.md)

## Mathematical model

[Complete LaTeX source](mathematical_model.tex)

![Mathematical model, page 1](assets/mathematical_model/page-01.svg)

![Mathematical model, page 2](assets/mathematical_model/page-02.svg)
