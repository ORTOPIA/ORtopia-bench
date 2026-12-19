# Dispatching Released Pickup-and-Delivery Lots with Stack Loading

**English** · [简体中文](README.md#chinese)

**P0278** · Warehousing, Logistics and Supply Chains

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
