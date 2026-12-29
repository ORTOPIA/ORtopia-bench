# Aircraft types, cruise speeds and swaps after flight disruption

**English** · [简体中文](README.zh-CN.md)

**P0179** · Aviation, Railways and Maritime Ports

**Source paper:** Aircraft Rescheduling with Cruise Speed Control

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0179 mathematical model, page 1 of 3](assets/mathematical_model/page-01.svg)

![P0179 mathematical model, page 2 of 3](assets/mathematical_model/page-02.svg)

![P0179 mathematical model, page 3 of 3](assets/mathematical_model/page-03.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

Following a flight disruption, an airline reassigns aircraft types, departure delays, and cruise speeds, and may exchange aircraft between eligible flight chains. Flying faster can reduce arrival delay but changes fuel use and emissions, while aircraft exchanges affect subsequent connections. The recovery plan must satisfy speed and delay bounds, turnaround requirements, and a limit on additional emissions. The airline minimizes the combined assessment of arrival delay, fuel and carbon, aircraft exchanges, and specified passenger costs.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Aktürk, M. Selim; Atamtürk, Alper; Gürel, Sinan. (2014). Aircraft Rescheduling with Cruise Speed Control. Operations Research, 62(4), 829–845. [DOI: 10.1287/opre.2014.1279](https://doi.org/10.1287/opre.2014.1279)

```bibtex
@article{P0179,
  author = {Akt{\"{u}}rk, M. Selim and Atamt{\"{u}}rk, Alper and G{\"{u}}rel, Sinan},
  title = {{Aircraft Rescheduling with Cruise Speed Control}},
  journal = {Operations Research},
  year = {2014},
  volume = {62},
  number = {4},
  pages = {829--845},
  doi = {10.1287/opre.2014.1279},
  url = {https://doi.org/10.1287/opre.2014.1279}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/opre.2014.1279) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/opre.2014.1279)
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
