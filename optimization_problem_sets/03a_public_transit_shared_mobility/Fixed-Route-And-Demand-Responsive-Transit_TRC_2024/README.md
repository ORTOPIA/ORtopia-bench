# Coordinating fixed-line and demand-responsive transit

**English** · [简体中文](README.zh-CN.md)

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

![P0123 mathematical model, page 1 of 2](assets/mathematical_model_en/page-01.svg)

![P0123 mathematical model, page 2 of 2](assets/mathematical_model_en/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

In large instance I003, the demand scenarios share a timetable for 120 scheduled trips on a 22-station line. Intermediate stops can be skipped. Operating cost per travel minute equals 0.55 plus 0.35 per module, for both scheduled segments and direct trips.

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
| [generator.py](generator.py) | Instance generator |
| [data_instances](data_instances/) | Input data by tier and case ID |
| [problem_description/with_symbols](problem_description/with_symbols) | Symbolic descriptions in Chinese and English |
| [problem_description/without_symbols](problem_description/without_symbols) | Plain-language descriptions in Chinese and English |
| [solver_code](solver_code) | Solvers and feasibility checking |

From this problem directory in the repository, run `python generator.py --help` to see the generation options. Published inputs are under `data_instances/` by tier and case ID. Use `solver_code/check_feasibility.py` to check a solution.


<!-- benchmark:standard-submission:start -->
Use the case-specific template under `solutions/<tier>/<case>/` when available. Otherwise, use [solution_template.json](solution_template.json) in the problem directory. Fill in the decisions. If the template includes `instance_sha256`, use the SHA-256 of the selected instance file. Remove the top-level `template` marker before submission.
<!-- benchmark:standard-submission:end -->
