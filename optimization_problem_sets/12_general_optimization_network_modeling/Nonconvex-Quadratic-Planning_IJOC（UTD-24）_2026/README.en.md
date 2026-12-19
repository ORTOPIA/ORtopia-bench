# Assessing Bounded Operating Plans with Fixed Reference Ranges

**English** · [简体中文](README.md#chinese)

**P0197** · General Optimization and Network Modeling

**Source paper:** Strong Partitioning and a Machine Learning Approximation for Accelerating the Global Optimization of Nonconvex Quadratically Constrained Quadratic Programs

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0197 mathematical model, page 1 of 2](assets/mathematical_model/page-01.svg)

![P0197 mathematical model, page 2 of 2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A planning team selects operating levels for a set of interacting activities. Each activity has an allowed range, and its level affects both direct costs and the costs and resource use arising from interactions with other activities. The team uses predefined reference intervals to approximate these interactions, keeping the interval selected for each activity consistent across assessments. The objective is to choose a low-cost overall allocation while satisfying the specified limits on the activities.
<!-- benchmark:scenario-summary:end -->

[Feasible solutions and lower bounds for large instance I013](validation/)

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Kannan, Rohit; Nagarajan, Harsha; Deka, Deepjyoti. (2026). Strong Partitioning and a Machine Learning Approximation for Accelerating the Global Optimization of Nonconvex Quadratically Constrained Quadratic Programs. INFORMS Journal on Computing, 38(5), 1323–1343. [DOI: 10.1287/ijoc.2023.0424](https://doi.org/10.1287/ijoc.2023.0424)

```bibtex
@article{P0197,
  author = {Kannan, Rohit and Nagarajan, Harsha and Deka, Deepjyoti},
  title = {{Strong Partitioning and a Machine Learning Approximation for Accelerating the Global Optimization of Nonconvex Quadratically Constrained Quadratic Programs}},
  journal = {INFORMS Journal on Computing},
  year = {2026},
  volume = {38},
  number = {5},
  pages = {1323--1343},
  doi = {10.1287/ijoc.2023.0424},
  url = {https://doi.org/10.1287/ijoc.2023.0424}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/ijoc.2023.0424) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/ijoc.2023.0424)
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
