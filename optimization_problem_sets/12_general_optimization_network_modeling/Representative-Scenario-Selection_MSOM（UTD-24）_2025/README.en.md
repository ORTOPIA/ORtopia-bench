# Fitting Shared Representative Scenarios to Grouped Observations

**English** · [简体中文](README.md#chinese)

**P0427** · General Optimization and Network Modeling

**Source paper:** Decarbonizing OCP

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0427 mathematical model, page 1 of 1](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A planning team summarizes grouped observations with a limited set of representative scenarios, for example to describe solar-generation patterns before later energy planning. All groups share the same representatives but may assign different probabilities to them. Each observation can distribute its weight across several representatives. The team jointly chooses representative values, allocation weights, and group-specific probabilities to minimize total weighted fitting error. If an observation belongs to several groups, each of those memberships contributes to the assessment.
<!-- benchmark:scenario-summary:end -->

[Recomputation record for large instance I011](validation/2026-11-19-p0427-i011.md)

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Bertsimas, Dimitris; Cory-Wright, Ryan; Digalakis, Vassilis, Jr. (2025). Decarbonizing OCP. Manufacturing & Service Operations Management, 27(6), 1760–1778. [DOI: 10.1287/msom.2022.0467](https://doi.org/10.1287/msom.2022.0467)

```bibtex
@article{P0427,
  author = {Bertsimas, Dimitris and Cory-Wright, Ryan and Digalakis, Jr., Vassilis},
  title = {{Decarbonizing OCP}},
  journal = {Manufacturing \& Service Operations Management},
  year = {2025},
  volume = {27},
  number = {6},
  pages = {1760--1778},
  doi = {10.1287/msom.2022.0467},
  url = {https://doi.org/10.1287/msom.2022.0467}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/msom.2022.0467) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/msom.2022.0467)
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
