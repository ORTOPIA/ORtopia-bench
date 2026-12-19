# Charging and Generating Schedules for an Energy Store

**English** · [简体中文](README.md#chinese)

**P0062** · Energy and Infrastructure

**Source paper:** Optimization Formulations for Storage Devices with Disjoint Operating Modes

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0062 mathematical model, page 1 of 1](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A storage operator uses time-dependent charging costs and generation revenues to decide when the device should charge, generate, or remain idle. Charging and generation cannot occur simultaneously, and power levels, energy conversion, and stored energy must stay within their operating limits. The initial energy level can be selected within its allowed range, and any specified final energy target must also be met. The operator coordinates the schedule to increase generation revenue after charging costs.
<!-- benchmark:scenario-summary:end -->


A single reservoir is scheduled for 500,010, 500,011 and 500,012 consecutive periods. Two complete feasible trajectories switch each interior period between charging and generation, establishing at least 1,000,016, 1,000,018 and 1,000,020 adjustable power decisions. The cases have zero minimum powers, and one period can span the full storage range. For any fixed sequence of modes, the continuous inventory levels satisfy order and endpoint constraints. A linear objective attains its optimum on levels drawn from the bounds, initial level and prescribed terminal level. A full-horizon dynamic program determines the shared boundaries. Gurobi verifies the original section MILPs, and the checker replays reservoir balance and revenue on the joined trajectory.

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Baldick, Ross; Chen, Yonghong; Huang, Bing. (2023). Optimization Formulations for Storage Devices with Disjoint Operating Modes. Operations Research, 71(6), 1978–1996. [DOI: 10.1287/opre.2023.2482](https://doi.org/10.1287/opre.2023.2482)

```bibtex
@article{P0062,
  author = {Baldick, Ross and Chen, Yonghong and Huang, Bing},
  title = {{Optimization Formulations for Storage Devices with Disjoint Operating Modes}},
  journal = {Operations Research},
  year = {2023},
  volume = {71},
  number = {6},
  pages = {1978--1996},
  doi = {10.1287/opre.2023.2482},
  url = {https://doi.org/10.1287/opre.2023.2482}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/opre.2023.2482) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/opre.2023.2482)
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
