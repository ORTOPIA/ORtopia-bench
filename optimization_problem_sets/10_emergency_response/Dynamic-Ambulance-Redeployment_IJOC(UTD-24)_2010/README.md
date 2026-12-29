# Ambulance redeployment after hospital handoff

**English** · [简体中文](README.zh-CN.md)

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

## Decisions

At each redeployment event, choose a permitted base using the observed fleet and call state. The instance specifies the event probabilities and discount weights.

[Instance index](data_instances) · [Generator](generator.py) · [Solver](solver_code/solver.py) · [Reference verifier](solver_code/check_feasibility.py) · [Solution template](solution_template.json)

Run `python generator.py --case I001 --out regenerated` in this directory to reconstruct the released small instance. Use `I004` for medium and `I008` for large.

[Associated empirical case and its evidence](../../../docs/real-data/iii-iv-2026-12-01/III-02/README.md)

## Mathematical model

[Complete LaTeX source](mathematical_model.tex)

![Mathematical model, page 1](assets/mathematical_model/page-01.svg)

![Mathematical model, page 2](assets/mathematical_model/page-02.svg)
