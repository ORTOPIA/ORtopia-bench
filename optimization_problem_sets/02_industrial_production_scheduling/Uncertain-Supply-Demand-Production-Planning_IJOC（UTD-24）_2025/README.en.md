# Production and Sales Planning with Production-Dependent Supply and Demand

**English** · [简体中文](README.md#chinese)

**P0006** · Industrial Production and Scheduling

Finance and Business. Product sales under each supply-and-demand scenario are coordinated with advance production plans to determine profit.

**Source paper:** Production Planning Under Demand and Endogenous Supply Uncertainty

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0006 mathematical model, page 1 of 2](assets/mathematical_model/page-01.svg)

![P0006 mathematical model, page 2 of 2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A manufacturer allocates several products across factories and chooses production levels before uncertain yields and demand become known. Those production choices influence which supply and demand distributions apply, so capacity planning and uncertainty cannot be considered separately. The firm prepares full-price and discounted sales arrangements for the resulting scenarios, respecting factory capacity, production limits, demand for full-price sales, and limits on discounted sales. All output must be accounted for in these sales channels. The aim is to maximize expected sales revenue after deducting production costs.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Hewitt, Mike; Pantuso, Giovanni. (2025). Production Planning Under Demand and Endogenous Supply Uncertainty. INFORMS Journal on Computing, 37(4), 831–855. [DOI: 10.1287/ijoc.2023.0067](https://doi.org/10.1287/ijoc.2023.0067)

```bibtex
@article{P0006,
  author = {Hewitt, Mike and Pantuso, Giovanni},
  title = {{Production Planning Under Demand and Endogenous Supply Uncertainty}},
  journal = {INFORMS Journal on Computing},
  year = {2025},
  volume = {37},
  number = {4},
  pages = {831--855},
  doi = {10.1287/ijoc.2023.0067},
  url = {https://doi.org/10.1287/ijoc.2023.0067}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/ijoc.2023.0067) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/ijoc.2023.0067)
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
