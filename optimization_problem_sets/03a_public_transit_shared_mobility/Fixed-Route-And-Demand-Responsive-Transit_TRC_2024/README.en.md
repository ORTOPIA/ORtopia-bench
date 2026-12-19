# Coordinating fixed-line and demand-responsive transit

**English** · [简体中文](README.md#chinese)

**P0123** · Public Transit and Shared Mobility

**Source paper:** Integrated timetabling and vehicle scheduling of an intermodal urban transit network: A distributionally robust optimization approach

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0123 mathematical model, page 1 of 3](assets/mathematical_model_en/page-01.svg)

![P0123 mathematical model, page 2 of 3](assets/mathematical_model_en/page-02.svg)

![P0123 mathematical model, page 3 of 3](assets/mathematical_model_en/page-03.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

One two-day all-stop timetable and eight feeder origins serve 52, 53 or 54 distinct positive-probability passenger demand scenarios. Each records actual group sizes and passenger arrivals. Alternative dispatch minutes on the same feeder route can serve groups that would otherwise board the next scheduled train. The generator evaluates the original chronological insertion choices and checks formations, passenger service, vehicle inventories and expected cost.

A transit operator coordinates scheduled corridor services with point-to-point demand-responsive trips. A common timetable and stopping plan are set before demand is known, while vehicle-module formations and direct trips can adapt to each scenario. Passenger groups travel together on the earliest available service. Vehicle capacity, intermediate-station module inventories, and minimum departure intervals must be respected. The operator seeks to balance expected passenger waiting and riding time against the operating costs of the selected service formations.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Xia, Dongyang; Ma, Jihui; Sharif Azadeh, Sh. (2024). Integrated timetabling and vehicle scheduling of an intermodal urban transit network: A distributionally robust optimization approach. Transportation Research Part C: Emerging Technologies, 162, Article 104610. [DOI: 10.1016/j.trc.2024.104610](https://doi.org/10.1016/j.trc.2024.104610)

```bibtex
@article{P0123,
  author = {Xia, Dongyang and Ma, Jihui and Sharif Azadeh, Sh.},
  title = {{Integrated timetabling and vehicle scheduling of an intermodal urban transit network: A distributionally robust optimization approach}},
  journal = {Transportation Research Part C: Emerging Technologies},
  year = {2024},
  volume = {162},
  pages = {104610},
  doi = {10.1016/j.trc.2024.104610},
  url = {https://doi.org/10.1016/j.trc.2024.104610}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trc.2024.104610) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trc.2024.104610)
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
