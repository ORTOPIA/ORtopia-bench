# Continuous-review Brownian inventory control with a positive replenishment lead time

[简体中文](README.md) · [English](README.en.md)

**P0531** · III-07 · Warehousing and Supply Chain Planning

Inventory changes continuously under Brownian disturbances. The manager can reduce it immediately, but replenishment arrives only after a positive lead time. The objective combines discounted holding and adjustment costs.

Source paper · *Instantaneous Control of Brownian Motion with a Positive Lead Time*. Mathematics of Operations Research, 2019. [DOI](https://doi.org/10.1287/moor.2018.0951)

## Problem statement

[Setting and assumptions](problem_description/model_details.md) · [Statement with notation](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md)

<!-- scenario-figure:start -->
## Scenario

![Inventory fluctuates over time. Reductions are immediate, while replenishments arrive after a lead time.](assets/scene_en.webp)

Inventory fluctuates over time. Reductions are immediate, while replenishments arrive after a lead time.
<!-- scenario-figure:end -->

## Instances and reference solutions

The generated model uses periodic review, finite order lots, discrete shocks and a finite horizon. Backward optimization over the replenishment pipeline and forward evaluation of the selected decisions certify the finite optimum.

| Scale | Instances | Variables | Constraints |
|---|---:|---:|---:|
| Small | 3 | 126,126–179,289 | 6,602–8,891 |
| Medium | 4 | 1,131,273–1,662,660 | 61,531–84,124 |
| Large | 3 | 26,364,573–33,745,644 | 1,249,767–1,549,380 |

The table gives scalar counts in the published instance formulation before computational elimination. Algorithms may reconstruct decisions from a compressed representation.

[Instance index](data_instances/instances_manifest.json) · [Generator](generator.py) · [Solver](solver_code/solver.py) · [Reference verifier](solver_code/check_feasibility.py)

[Associated empirical case and its evidence](../../../docs/real-data/iii-iv-2026-12-01/III-07/README.md)

## Mathematical model

[Complete LaTeX source](mathematical_model.tex)

![Mathematical model, page 1](assets/mathematical_model/page-01.svg)

![Mathematical model, page 2](assets/mathematical_model/page-02.svg)

![Mathematical model, page 3](assets/mathematical_model/page-03.svg)

![Mathematical model, page 4](assets/mathematical_model/page-04.svg)

![Mathematical model, page 5](assets/mathematical_model/page-05.svg)

![Mathematical model, page 6](assets/mathematical_model/page-06.svg)

![Mathematical model, page 7](assets/mathematical_model/page-07.svg)

![Mathematical model, page 8](assets/mathematical_model/page-08.svg)

![Mathematical model, page 9](assets/mathematical_model/page-09.svg)

![Mathematical model, page 10](assets/mathematical_model/page-10.svg)
