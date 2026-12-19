# Advance Actions and Information Acquisition Under Uncertain Costs

**English** · [简体中文](README.md#chinese)

**P0044** · General Optimization and Network Modeling

**Source paper:** Robust Optimization with Decision-Dependent Information Discovery

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0044 mathematical model, page 1 of 1](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

An organization faces uncertain operating costs and must choose advance actions, information to acquire, and a collection of subsequent action plans. All plans share the initial actions and information choices, but their later actions may differ. Each plan must remain within the permitted choices and resource limits. Information acquisition affects how uncertain costs are assessed, and the organization also chooses how the prepared plans are weighted in the overall arrangement. Its objective is to reduce the combined cost assessment within the specified uncertainty framework.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Vayanos, Phebe; Georghiou, Angelos; Yu, Han. (2026). Robust Optimization with Decision-Dependent Information Discovery. Management Science, 72(2), 1509–1528. [DOI: 10.1287/mnsc.2021.00160](https://doi.org/10.1287/mnsc.2021.00160)

```bibtex
@article{P0044,
  author = {Vayanos, Phebe and Georghiou, Angelos and Yu, Han},
  title = {{Robust Optimization with Decision-Dependent Information Discovery}},
  journal = {Management Science},
  year = {2026},
  volume = {72},
  number = {2},
  pages = {1509--1528},
  doi = {10.1287/mnsc.2021.00160},
  url = {https://doi.org/10.1287/mnsc.2021.00160}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/mnsc.2021.00160) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/mnsc.2021.00160)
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
