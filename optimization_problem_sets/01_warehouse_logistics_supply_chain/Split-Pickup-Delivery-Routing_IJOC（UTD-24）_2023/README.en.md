# Vehicle Routes for Split Pickup and Delivery of One Commodity

**English** · [简体中文](README.md#chinese)

**P0051** · Warehousing, Logistics and Supply Chains

**Source paper:** A New Exact Algorithm for Single-Commodity Vehicle Routing with Split Pickups and Deliveries

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0051 mathematical model, page 1 of 2](assets/mathematical_model/page-01.svg)

![P0051 mathematical model, page 2 of 2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A delivery company transports a single type of goods between pickup and delivery customers, allowing several vehicles to share an individual customer's demand. It chooses the travel connections used by each vehicle and the quantities handled at each customer so that all demands are met in total. Vehicle loads and cumulative travel times are limited, and closed cycles confined to customers are prohibited. The supplied network rules determine how depot and customer connections can be used, and all travel incurs the specified time and cost. The objective is to minimize total travel cost.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Li, Jiliu; Luo, Zhixing; Baldacci, Roberto; Qin, Hu; Xu, Zhou. (2023). A New Exact Algorithm for Single-Commodity Vehicle Routing with Split Pickups and Deliveries. INFORMS Journal on Computing, 35(1), 31–49. [DOI: 10.1287/ijoc.2022.1249](https://doi.org/10.1287/ijoc.2022.1249)

```bibtex
@article{P0051,
  author = {Li, Jiliu and Luo, Zhixing and Baldacci, Roberto and Qin, Hu and Xu, Zhou},
  title = {{A New Exact Algorithm for Single-Commodity Vehicle Routing with Split Pickups and Deliveries}},
  journal = {INFORMS Journal on Computing},
  year = {2023},
  volume = {35},
  number = {1},
  pages = {31--49},
  doi = {10.1287/ijoc.2022.1249},
  url = {https://doi.org/10.1287/ijoc.2022.1249}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/ijoc.2022.1249) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/ijoc.2022.1249)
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
