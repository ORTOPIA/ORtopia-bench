# Electric-bus operations on a time-and-location network

**English** · [简体中文](README.md#chinese)

**P0274** · Public Transit and Shared Mobility

**Source paper:** Integrated electric bus timetabling and scheduling problem

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0274 mathematical model, page 1 of 1](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A bus operator selects departure, waiting, travel, and service connections for electric buses on a supplied space-time network. Each vehicle must leave the common origin, reach the destination, and maintain connected flows at intermediate nodes. Pickup and drop-off counts for each request must match on the same vehicle. Whole-trip energy limits, specified mutually exclusive connections, and required coverage groups also apply. Energy use is accumulated across each vehicle’s selected connections, and the objective minimizes their total cost while meeting the stated service requirements.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Xu, Xiaoming; Yu, Yanhong; Long, Jiancheng. (2023). Integrated electric bus timetabling and scheduling problem. Transportation Research Part C: Emerging Technologies, 149, Article 104057. [DOI: 10.1016/j.trc.2023.104057](https://doi.org/10.1016/j.trc.2023.104057)

```bibtex
@article{P0274,
  author = {Xu, Xiaoming and Yu, Yanhong and Long, Jiancheng},
  title = {{Integrated electric bus timetabling and scheduling problem}},
  journal = {Transportation Research Part C: Emerging Technologies},
  year = {2023},
  volume = {149},
  pages = {104057},
  doi = {10.1016/j.trc.2023.104057},
  url = {https://doi.org/10.1016/j.trc.2023.104057}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trc.2023.104057) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trc.2023.104057)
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
