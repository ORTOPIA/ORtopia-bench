# Delivery routing with a positive-excess risk score

**English** · [简体中文](README.md#chinese)

**P0084** · Warehousing, Logistics and Supply Chains

**Source paper:** Data-Driven Stochastic Vehicle Routing Problems with Deadlines Under Decision-Dependent Travel Time

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0084 mathematical model, page 1 of 2](assets/mathematical_model/page-01.svg)

![P0084 mathematical model, page 2 of 2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A delivery operator chooses routes for a limited fleet of identical vehicles and evaluates their risk using supplied scoring records. The selected connections must serve every customer and satisfy route start–end consistency and the specified capacity requirements for customer groups. Each scoring record measures how far a route exceeds a common threshold, and only positive excess contributes to its risk assessment. The operator minimizes the total assessed risk, applying the stated scoring rules even to unused route positions.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language. This paper has been formally published online by the journal (Articles in Advance); volume, issue and page numbers have not yet been assigned.

Wang, Shanshan; Delage, Erick; Coelho, Leandro C. (2026). Data-Driven Stochastic Vehicle Routing Problems with Deadlines Under Decision-Dependent Travel Time. Manufacturing & Service Operations Management. Advance online publication (Articles in Advance). [DOI: 10.1287/msom.2024.0899](https://doi.org/10.1287/msom.2024.0899)

```bibtex
@article{P0084,
  author = {Wang, Shanshan and Delage, Erick and Coelho, Leandro C.},
  title = {{Data-Driven Stochastic Vehicle Routing Problems with Deadlines Under Decision-Dependent Travel Time}},
  journal = {Manufacturing \& Service Operations Management},
  year = {2026},
  note = {Advance online publication (Articles in Advance)},
  doi = {10.1287/msom.2024.0899},
  url = {https://doi.org/10.1287/msom.2024.0899}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/msom.2024.0899) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/msom.2024.0899) · [INFORMS publisher](https://pubsonline.informs.org/doi/10.1287/msom.2024.0899)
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
