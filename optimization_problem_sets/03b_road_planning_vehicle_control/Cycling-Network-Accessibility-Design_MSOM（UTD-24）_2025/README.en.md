# Choosing Transport Links and Junction Improvements for Accessibility

**English** · [简体中文](README.md#chinese)

**P0429** · Road Planning and Vehicle Control

**Source paper:** Machine Learning-Augmented Optimization of Large Bilevel and Two-Stage Stochastic Programs: Application to Cycling Network Design

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0429 mathematical model, page 1 of 2](assets/mathematical_model/page-01.svg)

![P0429 mathematical model, page 2 of 2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A transport planner improves selected links and nodes to increase accessibility, such as the usefulness of a comfortable cycling network. Link and node projects have separate budgets. Selected projects determine which candidate connections can be used and whether related node connections meet the improvement conditions. Travel flows for each origin-destination pair must satisfy the supplied accounting relationships, and accessibility is assessed from travel time. The objective maximizes total accessibility weighted by the importance of the different origin-destination pairs.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Chan, Timothy C. Y.; Lin, Bo; Saxe, Shoshanna. (2025). Machine Learning–Augmented Optimization of Large Bilevel and Two-Stage Stochastic Programs: Application to Cycling Network Design. Manufacturing & Service Operations Management, 27(6), 1851–1868. [DOI: 10.1287/msom.2024.1317](https://doi.org/10.1287/msom.2024.1317)

```bibtex
@article{P0429,
  author = {Chan, Timothy C. Y. and Lin, Bo and Saxe, Shoshanna},
  title = {{Machine Learning--Augmented Optimization of Large Bilevel and Two-Stage Stochastic Programs: Application to Cycling Network Design}},
  journal = {Manufacturing \& Service Operations Management},
  year = {2025},
  volume = {27},
  number = {6},
  pages = {1851--1868},
  doi = {10.1287/msom.2024.1317},
  url = {https://doi.org/10.1287/msom.2024.1317}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/msom.2024.1317) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/msom.2024.1317)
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

The large instances retain the sampled costs, travel times and origin–destination demands. Each ring vertex has two forward arcs. The solver enumerates every path that can meet each trip’s time limit and solves the resulting exact path projection with the shared upgrade budget. It then expands the selected paths into original arc flows for the complete Gurobi network design model and the public checker.
