# Fleet Loaded-Movement and Empty-Repositioning Decisions

**English** · [简体中文](README.zh-CN.md)

**P0449** · Freight and Delivery

**Source paper:** Sensitivity Analysis of a Dynamic Fleet Management Model Using Approximate Dynamic Programming

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

[LaTeX source](mathematical_model.tex).

![Mathematical model, page 1 of 3 pages](assets/mathematical_model/page-01.svg)

![Mathematical model, page 2 of 3 pages](assets/mathematical_model/page-02.svg)

![Mathematical model, page 3 of 3 pages](assets/mathematical_model/page-03.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

Assign available vehicles to loaded trips or empty moves while respecting origin stock and demand on every lane.

<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Topaloglu, Huseyin; Powell, Warren B. (2007). Sensitivity Analysis of a Dynamic Fleet Management Model Using Approximate Dynamic Programming. Operations Research, 55(2), 319–331. [DOI: 10.1287/opre.1060.0347](https://doi.org/10.1287/opre.1060.0347)

```bibtex
@article{P0449,
  author = {Topaloglu, Huseyin and Powell, Warren B.},
  title = {{Sensitivity Analysis of a Dynamic Fleet Management Model Using Approximate Dynamic Programming}},
  journal = {Operations Research},
  year = {2007},
  volume = {55},
  number = {2},
  pages = {319--331},
  doi = {10.1287/opre.1060.0347},
  url = {https://doi.org/10.1287/opre.1060.0347}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/opre.1060.0347) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/opre.1060.0347) · [INFORMS publisher](https://pubsonline.informs.org/doi/abs/10.1287/opre.1060.0347)
<!-- benchmark:paper-citation:end -->


| File or directory | Contents |
| --- | --- |
| [mathematical_model.tex](mathematical_model.tex) | Mathematical model |
| [generator.py](generator.py) | Instance generation with the repository tools |
| [data_instances](data_instances) | Input files by tier |
| [problem_description/with_symbols](problem_description/with_symbols) | Chinese and English symbolic descriptions |
| [problem_description/without_symbols](problem_description/without_symbols) | Chinese and English plain-language descriptions |
| [solver_code](solver_code) | Solver, mathematical checker and source manifest |

## Decisions by tier

Small and medium instances assign one fleet over successive periods. Each period minimizes movement cost plus the supplied continuation value. Only realized movement costs enter the trajectory total. In the large instance two fleets share load capacities in one period. Its objective includes both movement and continuation costs.

[Symbolic statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Model details](problem_description/model_details.md)

**Source version:** The attached PDF is an author manuscript recording acceptance in February 2006. The reference on this page gives the 2007 publication.

## Generate, solve and check

Run these commands from this problem directory for the released small case. Each stage minimizes dispatch plus continuation cost. The checker rules out improving cycles before summing realized dispatch costs.

```shell
python solver_code/small/I001/solve.py data_instances/small/I001/instance.json dispatch.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --scale small --case I001 --solution dispatch.json
```

<!-- benchmark:standard-submission:start -->
## Submission format

Select the template for your instance.

[Small I001](solutions/small/I001/solution_template.json) · [Medium I001](solutions/medium/I001/solution_template.json) · [Large](solution_template.json)
<!-- benchmark:standard-submission:end -->
