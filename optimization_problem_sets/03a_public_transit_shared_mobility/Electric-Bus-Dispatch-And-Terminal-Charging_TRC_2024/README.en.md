# Electric Bus Departures and Charging at One Terminal

**English** · [简体中文](README.md#chinese)

**P0114** · Public Transit and Shared Mobility

Energy and Infrastructure. Coordinate vehicle or flight service plans with replenishment plans, choosing charging times, durations, or energy quantities.

**Source paper:** A mixed-integer programming-based Q-learning approach for electric bus scheduling with multiple termini and service routes

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0114 mathematical model, page 1 of 3](assets/mathematical_model_en/page-01.svg)

![P0114 mathematical model, page 2 of 3](assets/mathematical_model_en/page-02.svg)

![P0114 mathematical model, page 3 of 3](assets/mathematical_model_en/page-03.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

An electric-bus terminal assigns arriving vehicles to passenger services or empty movements during one rolling period and schedules charging. The number of departures determines each route’s headway and departure positions. Vehicles must be available before departure and have sufficient energy for their tasks. Charging uses fixed subperiods with limited simultaneous spaces. The terminal balances passenger-service and empty-movement targets, charging rewards, and energy shortfalls, while treating conditions at other terminals as given.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Yan, Yimo; Wen, Haomin; Deng, Yang; Chow, Andy H.F.; Wu, Qihao; Kuo, Yong-Hong. (2024). A mixed-integer programming-based Q-learning approach for electric bus scheduling with multiple termini and service routes. Transportation Research Part C: Emerging Technologies, 162, Article 104570. [DOI: 10.1016/j.trc.2024.104570](https://doi.org/10.1016/j.trc.2024.104570)

```bibtex
@article{P0114,
  author = {Yan, Yimo and Wen, Haomin and Deng, Yang and Chow, Andy H.F. and Wu, Qihao and Kuo, Yong-Hong},
  title = {{A mixed-integer programming-based Q-learning approach for electric bus scheduling with multiple termini and service routes}},
  journal = {Transportation Research Part C: Emerging Technologies},
  year = {2024},
  volume = {162},
  pages = {104570},
  doi = {10.1016/j.trc.2024.104570},
  url = {https://doi.org/10.1016/j.trc.2024.104570}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trc.2024.104570) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trc.2024.104570)
<!-- benchmark:paper-citation:end -->

| File or directory | Contents |
| --- | --- |
| [paper.pdf](paper.pdf) | Source paper |
| [mathematical_model.tex](mathematical_model.tex) | Mathematical model |
| [generator.py](generator.py) | Single-file instance generation, solving and feasibility validation |
| [data_instances](data_instances/README.en.md) | Three small, four medium and three large instances with corresponding results |
| [problem_description/with_symbols](problem_description/with_symbols) | Symbolic descriptions in Chinese and English |
| [problem_description/without_symbols](problem_description/without_symbols) | Plain-language descriptions in Chinese and English |
| [solver_code](solver_code) | Solvers and feasibility checking |

`generator.py` contains the instance construction, solver and feasibility validation code together with the required base data, and runs as a standalone file. Run `python generator.py --help` for scale, seed and output options. Install the third-party libraries used by the problem and configure a license for models using Gurobi.


<!-- benchmark:standard-submission:start -->
Standard submission: all ten instances of this problem share [solution_template.json](solution_template.json) in the problem directory. In a copy, enter the SHA-256 of the selected instance file and your own decisions. Remove the top-level `template` marker and save as `my_solution.json`. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->

## Decisions and verification for large instances

All buses share the departures on two routes and one charging pile. Every bus can operate either route at any of its headways. A charger reservation counts only if arrival, departure buffers and battery headroom admit a positive charge. Four complete schedules exercise both routes, first and last departures, and the shared pile.
