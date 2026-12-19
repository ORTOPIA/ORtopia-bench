# Steady hydraulic pressure and flow planning

**English** · [简体中文](README.md#chinese)

**P0213** · Energy and Infrastructure

**Source paper:** Solving Highly Detailed Gas Transport MINLPs: Block Separability and Penalty Alternating Direction Methods

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0213 mathematical model, page 1 of 2](assets/mathematical_model/page-01.svg)

![P0213 mathematical model, page 2 of 2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A network operator determines steady-state pressures and flows in a directed network of entry, exit, and internal nodes. It chooses nodal pressures, external inflows or withdrawals, and connection flows while maintaining flow balance. Pipes and specified hydraulic resistors impose their pressure-loss relationships, and prescribed bounds define allowable pressures and flows. The operator compares complete arrangements using the supplied operating-evaluation rules, seeking the pressure and flow configuration with the lowest combined evaluation.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Geißler, Björn; Morsi, Antonio; Schewe, Lars; Schmidt, Martin. (2018). Solving Highly Detailed Gas Transport MINLPs: Block Separability and Penalty Alternating Direction Methods. INFORMS Journal on Computing, 30(2), 309–323. [DOI: 10.1287/ijoc.2017.0780](https://doi.org/10.1287/ijoc.2017.0780)

```bibtex
@article{P0213,
  author = {Gei{\ss}ler, Bj{\"{o}}rn and Morsi, Antonio and Schewe, Lars and Schmidt, Martin},
  title = {{Solving Highly Detailed Gas Transport MINLPs: Block Separability and Penalty Alternating Direction Methods}},
  journal = {INFORMS Journal on Computing},
  year = {2018},
  volume = {30},
  number = {2},
  pages = {309--323},
  doi = {10.1287/ijoc.2017.0780},
  url = {https://doi.org/10.1287/ijoc.2017.0780}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/ijoc.2017.0780) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/ijoc.2017.0780)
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
