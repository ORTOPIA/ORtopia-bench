# Current delivery routes and future driver dispatch

**English** · [简体中文](README.md#chinese)

**P0067** · Warehousing, Logistics and Supply Chains

**Source paper:** On-Demand Delivery from Stores: Dynamic Dispatching and Routing with Random Demand

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0067 mathematical model, page 1 of 3](assets/mathematical_model_en/page-01.svg)

![P0067 mathematical model, page 2 of 3](assets/mathematical_model_en/page-02.svg)

![P0067 mathematical model, page 3 of 3](assets/mathematical_model_en/page-03.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

At the current dispatch time, a delivery store must route all orders that are ready while retaining enough driver capacity for later work. Current routes must respect vehicle capacity and delivery deadlines, and drivers become available again only after returning to the store. Earlier departures and longer current routes can both consume future capacity. Using supplied estimates of future delivery costs and driver occupancy, the store coordinates present routes and later dispatch numbers to balance current customer delivery times with future service costs.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Liu, Sheng; Luo, Zhixing. (2023). On-Demand Delivery from Stores: Dynamic Dispatching and Routing with Random Demand. Manufacturing & Service Operations Management, 25(2), 595–612. [DOI: 10.1287/msom.2022.1171](https://doi.org/10.1287/msom.2022.1171)

```bibtex
@article{P0067,
  author = {Liu, Sheng and Luo, Zhixing},
  title = {{On-Demand Delivery from Stores: Dynamic Dispatching and Routing with Random Demand}},
  journal = {Manufacturing \& Service Operations Management},
  year = {2023},
  volume = {25},
  number = {2},
  pages = {595--612},
  doi = {10.1287/msom.2022.1171},
  url = {https://doi.org/10.1287/msom.2022.1171}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/msom.2022.1171) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/msom.2022.1171)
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
