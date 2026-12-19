# Facilities, capacity, pricing and finance in a multi-period supply chain

**English** · [简体中文](README.md#chinese)

**P0184** · Warehousing, Logistics and Supply Chains

Industrial Production and Scheduling. Choose production-capacity installation and expansion in each period.
Finance and Business. Choose product price levels in each period while coordinating investment budgets and funds carried forward.

**Source paper:** Dynamic supply chain network design with capacity planning and multi-period pricing

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0184 mathematical model, page 1 of 3](assets/mathematical_model_en/page-01.svg)

![P0184 mathematical model, page 2 of 3](assets/mathematical_model_en/page-02.svg)

![P0184 mathematical model, page 3 of 3](assets/mathematical_model_en/page-03.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A company plans factories, warehouses, production capacity, product prices, and material flows over several periods. Price levels determine regional demand, while shortages reduce sales revenue and incur penalties. Opened facilities remain in operation, and production, transportation, storage, and handling capacities are limited. Capital investments must fit period budgets and available carried-forward funds. The company coordinates network expansion, pricing, and daily operations to maximize operating net income together with the value of funds remaining at the horizon.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Fattahi, Mohammad; Mahootchi, Masoud; Govindan, Kannan; Moattar Husseini, Seyed Mohammad. (2015). Dynamic supply chain network design with capacity planning and multi-period pricing. Transportation Research Part E: Logistics and Transportation Review, 81, 169–202. [DOI: 10.1016/j.tre.2015.06.007](https://doi.org/10.1016/j.tre.2015.06.007)

```bibtex
@article{P0184,
  author = {Fattahi, Mohammad and Mahootchi, Masoud and Govindan, Kannan and Moattar Husseini, Seyed Mohammad},
  title = {{Dynamic supply chain network design with capacity planning and multi-period pricing}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2015},
  volume = {81},
  pages = {169--202},
  doi = {10.1016/j.tre.2015.06.007},
  url = {https://doi.org/10.1016/j.tre.2015.06.007}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.tre.2015.06.007) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.tre.2015.06.007)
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
