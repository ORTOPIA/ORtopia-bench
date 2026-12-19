# Generation, Storage and Sales in a Two-Settlement Electricity Market

**English** · [简体中文](README.md#chinese)

**P0013** · Energy and Infrastructure

Finance and Business. Choose electricity sales separately in day-ahead and real-time markets.

**Source paper:** Integrated Stochastic Optimal Self-Scheduling for Two-Settlement Electricity Markets

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0013 mathematical model, page 1 of 1](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

An electricity operator commits day-ahead sales and then adapts real-time sales, thermal generation, and storage operations as conditions unfold. Available wind power and market conditions vary across scenarios, but the advance sales plan remains shared. Every operating decision must balance electricity supply and sales while respecting generator output ranges, ramping capability, minimum running and shutdown periods, and storage limits. The operator coordinates these resources to maximize expected revenue from the two markets after generation, startup, shutdown, and storage operating costs.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Pan, Kai; Guan, Yongpei. (2022). Integrated Stochastic Optimal Self-Scheduling for Two-Settlement Electricity Markets. INFORMS Journal on Computing, 34(3), 1819–1840. [DOI: 10.1287/ijoc.2021.1150](https://doi.org/10.1287/ijoc.2021.1150)

```bibtex
@article{P0013,
  author = {Pan, Kai and Guan, Yongpei},
  title = {{Integrated Stochastic Optimal Self-Scheduling for Two-Settlement Electricity Markets}},
  journal = {INFORMS Journal on Computing},
  year = {2022},
  volume = {34},
  number = {3},
  pages = {1819--1840},
  doi = {10.1287/ijoc.2021.1150},
  url = {https://doi.org/10.1287/ijoc.2021.1150}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/ijoc.2021.1150) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/ijoc.2021.1150)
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
