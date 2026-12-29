# Continuous Control Intensities Under Uncertain Quantum Evolution

**English** · [简体中文](README.zh-CN.md)

**P0056** · Information and Quantum Technology

**Source paper:** Binary Quantum Control Optimization with Uncertain Hamiltonians

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0056 mathematical model, page 1 of 1](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A quantum-control experiment requires a schedule of continuously adjustable strengths across several control channels. The same schedule must be evaluated under different disturbances affecting both the system's natural evolution and the applied controls. Using the specified stepwise approximation, the planner compares the resulting final states with the desired target. The aim is to balance average performance, the risk of poor outcomes, and the cost of total control strength departing from its reference level.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Fei, Xinyu; Brady, Lucas T.; Larson, Jeffrey; Leyffer, Sven; Shen, Siqian. (2025). Binary Quantum Control Optimization with Uncertain Hamiltonians. INFORMS Journal on Computing, 37(1), 86–106. [DOI: 10.1287/ijoc.2024.0560](https://doi.org/10.1287/ijoc.2024.0560)

```bibtex
@article{P0056,
  author = {Fei, Xinyu and Brady, Lucas T. and Larson, Jeffrey and Leyffer, Sven and Shen, Siqian},
  title = {{Binary Quantum Control Optimization with Uncertain Hamiltonians}},
  journal = {INFORMS Journal on Computing},
  year = {2025},
  volume = {37},
  number = {1},
  pages = {86--106},
  doi = {10.1287/ijoc.2024.0560},
  url = {https://doi.org/10.1287/ijoc.2024.0560}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/ijoc.2024.0560) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/ijoc.2024.0560)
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
