# Selecting Delivery Routes to Serve Every Customer Once

**English** · [简体中文](README.md#chinese)

**P0433** · Warehousing, Logistics and Supply Chains

**Source paper:** RouteOpt: An Open-Source Modular Exact Solver for Vehicle Routing Problems

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0433 mathematical model, page 1 of 1](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A delivery manager selects a combination of supplied feasible routes. Each candidate has a fixed cost and a specified list of customers it serves, with individual route requirements such as payload or service timing already reflected in the candidate set. Every customer must be covered exactly once, so selected routes may neither omit customers nor duplicate their service. The objective is to minimize the total cost of the chosen combination within the supplied route collection.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language. This paper has been formally published online by the journal (Articles in Advance); volume, issue and page numbers have not yet been assigned.

You, Zhengzhong; Yang, Yu. (2026). RouteOpt: An Open-Source Modular Exact Solver for Vehicle Routing Problems. INFORMS Journal on Computing. Advance online publication (Articles in Advance). [DOI: 10.1287/ijoc.2025.1415](https://doi.org/10.1287/ijoc.2025.1415)

```bibtex
@article{P0433,
  author = {You, Zhengzhong and Yang, Yu},
  title = {{RouteOpt: An Open-Source Modular Exact Solver for Vehicle Routing Problems}},
  journal = {INFORMS Journal on Computing},
  year = {2026},
  note = {Advance online publication (Articles in Advance)},
  doi = {10.1287/ijoc.2025.1415},
  url = {https://doi.org/10.1287/ijoc.2025.1415}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/ijoc.2025.1415) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/ijoc.2025.1415) · [INFORMS publisher](https://pubsonline.informs.org/doi/10.1287/ijoc.2025.1415)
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

The large instances contain 1,000,000 to 1,000,002 customers and one shared set of customer coverage equalities. The generator prices the partition routes within the original ranges and samples alternatives at or above the sum of their customer cost shares. The native integer master retains the partition and singleton routes. Every one of the roughly 4.5 million proposed routes is then priced, and the full route vector and original cost are checked against the dual bound.
