# Ambulance redeployment with six-basis approximate policy iteration

[简体中文](README.md) · [English](README.en.md)

**P0526** · III-02

When an ambulance finishes transferring a patient to a hospital, the operator chooses a base for it. The decision trades current coverage against the risk of late responses to future calls.

Source paper · *Approximate Dynamic Programming for Ambulance Redeployment*. INFORMS Journal on Computing, 2010. [DOI](https://doi.org/10.1287/ijoc.1090.0345)

## Problem statement

[Setting and assumptions](problem_description/model_details.md) · [Statement with notation](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md)

<!-- scenario-figure:start -->
## Scenario

![After a hospital handoff, the dispatcher selects a new ambulance base using fleet locations and call status.](assets/scene_en.webp)

After a hospital handoff, the dispatcher selects a new ambulance base using fleet locations and call status.
<!-- scenario-figure:end -->

## Instances and reference solutions

The ten finite-state instances aggregate locations and service phases, retain one waiting request, and use a discrete clock. Backward induction and state-by-state action bounds certify optimal redeployment within that representation.

| Scale | Instances | Variables | Constraints |
|---|---:|---:|---:|
| Small | 3 | 989,156 | 943,703 |
| Medium | 4 | 16,491,693 | 14,894,875 |
| Large | 3 | 271,144,635 | 227,753,304 |

The table gives scalar counts in the published instance formulation before computational elimination. Algorithms may reconstruct decisions from a compressed representation.

[Instance index](data_instances/instances_manifest.json) · [Generator](generator.py) · [Solver](solver_code/solver.py) · [Reference verifier](solver_code/check_feasibility.py)

[Associated empirical case and its evidence](../../../docs/real-data/iii-iv-2026-12-01/III-02/README.md)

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
