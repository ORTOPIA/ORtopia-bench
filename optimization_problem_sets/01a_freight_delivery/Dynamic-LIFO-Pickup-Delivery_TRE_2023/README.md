# Dispatching Released Pickup-and-Delivery Lots with Stack Loading

**English** · [简体中文](README.zh-CN.md)

**P0278** · Freight and Delivery

**Source paper:** A hierarchical optimization approach for dynamic pickup and delivery problem with LIFO constraints

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0278 mathematical model, page 1 of 1](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A transport dispatcher schedules factory visits, batch pickups and deliveries, and loading-bay use as orders become available. Each batch is collected and delivered by the same vehicle, with last-in-first-out loading and vehicle capacity respected. Decisions may use only released orders and committed states, while accounting for vehicle availability, travel and handling time, and competition for limited loading bays. A parent order finishes when its last batch is delivered. The objective combines parent-order lateness costs with average distance across the entire fleet.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Du, Jianhui; Zhang, Zhiqin; Wang, Xu; Lau, Hoong Chuin. (2023). A hierarchical optimization approach for dynamic pickup and delivery problem with LIFO constraints. Transportation Research Part E: Logistics and Transportation Review, 175, Article 103131. [DOI: 10.1016/j.tre.2023.103131](https://doi.org/10.1016/j.tre.2023.103131)

```bibtex
@article{P0278,
  author = {Du, Jianhui and Zhang, Zhiqin and Wang, Xu and Lau, Hoong Chuin},
  title = {{A hierarchical optimization approach for dynamic pickup and delivery problem with LIFO constraints}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2023},
  volume = {175},
  pages = {103131},
  doi = {10.1016/j.tre.2023.103131},
  url = {https://doi.org/10.1016/j.tre.2023.103131}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.tre.2023.103131) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.tre.2023.103131)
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
