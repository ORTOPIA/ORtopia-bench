# Thermal generation, wind and storage dispatch

**English** · [简体中文](README.md#chinese)

**P0167** · Energy and Infrastructure

**Source paper:** Unit Commitment Problem with Energy Storage Under Correlated Renewables Uncertainty

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0167 mathematical model, page 1 of 2](assets/mathematical_model/page-01.svg)

![P0167 mathematical model, page 2 of 2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A power operator schedules thermal generation and storage over several periods using a supplied wind-power trajectory. Generators must respect output, ramping, and minimum operating or shutdown requirements. Storage has energy, power, and efficiency limits, while network flows must satisfy line capacities and nodal balances. Wind may be curtailed, and load reduction or surplus-generation disposal can incur penalties. The operator minimizes generation expense together with these balancing penalties over the full planning horizon.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Cordera, Felipe; Moreno, Rodrigo; Ordoñez, Fernando. (2023). Unit Commitment Problem with Energy Storage Under Correlated Renewables Uncertainty. Operations Research, 71(6), 1960–1977. [DOI: 10.1287/opre.2021.0211](https://doi.org/10.1287/opre.2021.0211)

```bibtex
@article{P0167,
  author = {Cordera, Felipe and Moreno, Rodrigo and Ordo{\~{n}}ez, Fernando},
  title = {{Unit Commitment Problem with Energy Storage Under Correlated Renewables Uncertainty}},
  journal = {Operations Research},
  year = {2023},
  volume = {71},
  number = {6},
  pages = {1960--1977},
  doi = {10.1287/opre.2021.0211},
  url = {https://doi.org/10.1287/opre.2021.0211}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/opre.2021.0211) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/opre.2021.0211)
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
