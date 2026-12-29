# Choosing Pickup-and-Delivery Routes with Time-Varying Travel Speeds

**English** · [简体中文](README.zh-CN.md)

**P0415** · Freight and Delivery

**Source paper:** The time-dependent pickup and delivery problem with time windows

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0415 mathematical model, page 1 of 1](assets/mathematical_model_en/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A transport operator chooses which pickup-and-delivery requests to accept and how to route a limited fleet. Accepted requests must be collected before delivery by the same vehicle, with payload capacity and service time windows respected. Road speeds vary over time, so travel crossing several speed periods is accumulated continuously; service and waiting also consume operating time. The objective maximizes accepted-request revenue after vehicle activation and total journey-time costs, allowing requests to be declined when they do not fit a profitable feasible plan.
<!-- benchmark:scenario-summary:end -->

The large cases contain two pickup appointment windows competing for five vehicles. Each compressed request row contains the pickup and delivery positions, load and fare; distances are absolute position differences. Travel time on each route depends on its departure time and the seven speed intervals it may cross.

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Sun, Peng; Veelenturf, Lucas P.; Hewitt, Mike; Van Woensel, Tom. (2018). The time-dependent pickup and delivery problem with time windows. Transportation Research Part B: Methodological, 116, 1–24. [DOI: 10.1016/j.trb.2018.07.002](https://doi.org/10.1016/j.trb.2018.07.002)

```bibtex
@article{P0415,
  author = {Sun, Peng and Veelenturf, Lucas P. and Hewitt, Mike and Van Woensel, Tom},
  title = {{The time-dependent pickup and delivery problem with time windows}},
  journal = {Transportation Research Part B: Methodological},
  year = {2018},
  volume = {116},
  pages = {1--24},
  doi = {10.1016/j.trb.2018.07.002},
  url = {https://doi.org/10.1016/j.trb.2018.07.002}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trb.2018.07.002) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trb.2018.07.002)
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
