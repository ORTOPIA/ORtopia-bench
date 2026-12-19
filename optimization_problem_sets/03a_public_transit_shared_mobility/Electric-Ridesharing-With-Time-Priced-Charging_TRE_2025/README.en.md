# Electric ride sharing with timed charging

**English** · [简体中文](README.md#chinese)

**P0055** · Public Transit and Shared Mobility

Energy and Infrastructure. Coordinate vehicle or flight service plans with replenishment plans, choosing charging times, durations, or energy quantities.

**Source paper:** The electric vehicle dial-a-ride problem: Integrating ride-sharing and time-of-use electricity pricing

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0055 mathematical model, page 1 of 5](assets/mathematical_model/page-01.svg)

![P0055 mathematical model, page 2 of 5](assets/mathematical_model/page-02.svg)

![P0055 mathematical model, page 3 of 5](assets/mathematical_model/page-03.svg)

![P0055 mathematical model, page 4 of 5](assets/mathematical_model/page-04.svg)

![P0055 mathematical model, page 5 of 5](assets/mathematical_model/page-05.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

An electric ride-sharing operator schedules passenger service and charging stops, choosing charging start and finish times under time-of-use electricity prices. All requests must be served within vehicle capacity, service windows, ride-time limits, energy requirements, and minimum return charge. Vehicles must be empty while charging. The specified service sequence also prevents a vehicle from going directly from a pickup to that request's own drop-off. The operator coordinates routes and charging to minimize electricity costs, distance-based travel costs, and the cost of passenger ride time beyond a direct journey.
<!-- benchmark:scenario-summary:end -->


One vehicle serves 512, 516 and 520 ride requests. The verifier checks the chosen arcs, passenger loads, battery levels, service times and time-of-use charging bills. The reference tours attain the original travel bound. The direct decision counts for I001, I002 and I003 are at least 1,038,360, 1,054,728 and 1,071,224, respectively.

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Dong, Huichang; Luo, Zhixing; Huang, Nan; Hu, Hongjian; Qin, Hu. (2025). The electric vehicle dial-a-ride problem: Integrating ride-sharing and time-of-use electricity pricing. Transportation Research Part E: Logistics and Transportation Review, 194, Article 103946. [DOI: 10.1016/j.tre.2024.103946](https://doi.org/10.1016/j.tre.2024.103946)

```bibtex
@article{P0055,
  author = {Dong, Huichang and Luo, Zhixing and Huang, Nan and Hu, Hongjian and Qin, Hu},
  title = {{The electric vehicle dial-a-ride problem: Integrating ride-sharing and time-of-use electricity pricing}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2025},
  volume = {194},
  pages = {103946},
  doi = {10.1016/j.tre.2024.103946},
  url = {https://doi.org/10.1016/j.tre.2024.103946}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.tre.2024.103946) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.tre.2024.103946)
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
