# Electric-Vehicle Deliveries with Time-Dependent Charging and Discharging

**English** · [简体中文](README.zh-CN.md)

**P0363** · Freight and Delivery

Energy and Infrastructure. Schedule vehicle charging and energy export under time-of-use electricity prices.

**Source paper:** Electric vehicle routing with charging/discharging under time-variant electricity prices

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0363 mathematical model, page 1 of 1](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A delivery operator combines electric-vehicle routing with daytime charging and discharging under time-varying purchase and sale prices. Vehicles leave fully charged and loaded, serve customers within time windows, and respect payload, battery, and travel-to-charging timing limits. Energy must be conserved along each route and remain within battery bounds throughout every charging period. The objective minimizes daytime electricity purchases less sales revenue, plus the cost of overnight charging to restore full batteries after vehicles return and finish their daytime activities.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Lin, Bo; Ghaddar, Bissan; Nathwani, Jatin. (2021). Electric vehicle routing with charging/discharging under time-variant electricity prices. Transportation Research Part C: Emerging Technologies, 130, Article 103285. [DOI: 10.1016/j.trc.2021.103285](https://doi.org/10.1016/j.trc.2021.103285)

```bibtex
@article{P0363,
  author = {Lin, Bo and Ghaddar, Bissan and Nathwani, Jatin},
  title = {{Electric vehicle routing with charging/discharging under time-variant electricity prices}},
  journal = {Transportation Research Part C: Emerging Technologies},
  year = {2021},
  volume = {130},
  pages = {103285},
  doi = {10.1016/j.trc.2021.103285},
  url = {https://doi.org/10.1016/j.trc.2021.103285}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trc.2021.103285) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trc.2021.103285)
<!-- benchmark:paper-citation:end -->

| File or directory | Contents |
| --- | --- |
| [mathematical_model.tex](mathematical_model.tex) | Mathematical model |
| [generator.py](generator.py) | Instance generation |
| [data_instances](data_instances/) | Small, medium, large and empirical inputs in the small, medium, large and real directories |
| [problem_description/with_symbols](problem_description/with_symbols) | Symbolic descriptions in Chinese and English |
| [problem_description/without_symbols](problem_description/without_symbols) | Plain-language descriptions in Chinese and English |
| [solver_code](solver_code) | Solvers and feasibility checking |

Run `python generator.py --help` in the problem directory for generation options. Solver code is in `solver_code/`. Use [check_feasibility.py](solver_code/check_feasibility.py) for feasibility checks.


<!-- benchmark:standard-submission:start -->
Run [prepare.py](../../../prepare.py) from the repository root with the problem ID, tier and case ID. Use the returned `solution_template.json`. The script selects a template in the instance directory or `solutions/<tier>/<case>/` before using the [problem template](solution_template.json). Fill in your decisions, keep any instance hash matched to the selected file and remove the `template` flag if present.
<!-- benchmark:standard-submission:end -->


The large tier retains customer time windows, payload, vehicle charge and period-specific charging and discharging on one delivery corridor. The size option controls customer count, --periods sets energy-trading resolution, and --charging-stations sets the number of public chargers. Battery charge must stay within its bounds at the end of every period. The checker replays the decisions, charging intervals and selected travel arcs. The default_zero_named_v1 decision map lists its nonzero original coordinates in nonzero_values.
