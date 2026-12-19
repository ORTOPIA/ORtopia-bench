# Planning Depot Routes with a Limited Vehicle Fleet

**English** · [简体中文](README.md#chinese)

**P0122** · Warehousing, Logistics and Supply Chains

**Source paper:** AILS-II: An Adaptive Iterated Local Search Heuristic for the Large-Scale Capacitated Vehicle Routing Problem

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0122 mathematical model, page 1 of 1](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A distribution manager routes a limited fleet from a common depot to serve all customers and return. Every customer belongs to exactly one route, travel uses the supplied road connections, and each route’s total demand must fit within vehicle capacity. The manager decides both how many vehicles to use and the order in which they visit customers; unused vehicles may remain idle. The objective is to minimize total travel cost while providing complete customer coverage.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Máximo, Vinícius R.; Cordeau, Jean-François; Nascimento, Mariá C. V. (2024). AILS-II: An Adaptive Iterated Local Search Heuristic for the Large-Scale Capacitated Vehicle Routing Problem. INFORMS Journal on Computing, 36(4), 974–986. [DOI: 10.1287/ijoc.2023.0106](https://doi.org/10.1287/ijoc.2023.0106)

```bibtex
@article{P0122,
  author = {M{\'{a}}ximo, Vin{\'{\i}}cius R. and Cordeau, Jean-Fran{\c{c}}ois and Nascimento, Mari{\'{a}} C. V.},
  title = {{AILS-II: An Adaptive Iterated Local Search Heuristic for the Large-Scale Capacitated Vehicle Routing Problem}},
  journal = {INFORMS Journal on Computing},
  year = {2024},
  volume = {36},
  number = {4},
  pages = {974--986},
  doi = {10.1287/ijoc.2023.0106},
  url = {https://doi.org/10.1287/ijoc.2023.0106}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/ijoc.2023.0106) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/ijoc.2023.0106)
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
