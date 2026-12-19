# Scheduling Power-Equipment Maintenance from Reliability and Cost Records

**English** · [简体中文](README.md#chinese)

**P0214** · Energy and Infrastructure

**Source paper:** An Integrated Predictive Maintenance and Operations Scheduling Framework for Power Systems Under Failure Uncertainty

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0214 mathematical model, page 1 of 2](assets/mathematical_model/page-01.svg)

![P0214 mathematical model, page 2 of 2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A power-system operator schedules maintenance for selected generators and transmission lines, including the option of no maintenance within the horizon. One common schedule is used across scenarios. A complete supplied reliability classification excludes unacceptable schedules under uncertain equipment failures, alongside additional retained reliability checks. Operating costs are assessed through the available cost records and consistency requirements. The objective is to minimize expected maintenance expenditure and operating-cost allowances among schedules meeting these reliability conditions.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Okumuşoğlu, Bahar Cennet; Basciftci, Beste; Kocuk, Burak. (2024). An Integrated Predictive Maintenance and Operations Scheduling Framework for Power Systems Under Failure Uncertainty. INFORMS Journal on Computing, 36(5), 1335–1358. [DOI: 10.1287/ijoc.2022.0154](https://doi.org/10.1287/ijoc.2022.0154)

```bibtex
@article{P0214,
  author = {Okumu{\c{s}}o{\u{g}}lu, Bahar Cennet and Basciftci, Beste and Kocuk, Burak},
  title = {{An Integrated Predictive Maintenance and Operations Scheduling Framework for Power Systems Under Failure Uncertainty}},
  journal = {INFORMS Journal on Computing},
  year = {2024},
  volume = {36},
  number = {5},
  pages = {1335--1358},
  doi = {10.1287/ijoc.2022.0154},
  url = {https://doi.org/10.1287/ijoc.2022.0154}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/ijoc.2022.0154) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/ijoc.2022.0154)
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
