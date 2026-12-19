# Production and Delivery Before and After Demand Is Revealed

**English** · [简体中文](README.md#chinese)

**P0030** · Warehousing, Logistics and Supply Chains

Industrial Production and Scheduling. Choose production quantities and delivery plans jointly.

**Source paper:** Benders Decomposition for Production Routing Under Demand Uncertainty

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0030 mathematical model, page 1 of 2](assets/mathematical_model_en/page-01.svg)

![P0030 mathematical model, page 2 of 2](assets/mathematical_model_en/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A manufacturer supplies customers from one factory over several periods. Before demand is known, it commits to production activation, vehicle use, and delivery routes. Once the full demand situation is revealed, it adjusts production quantities, inventories, deliveries, and recorded shortfalls. Factory capacity, vehicle loads, customer storage, and the committed visits limit those adjustments, with each customer visited by at most one vehicle per period. The manufacturer seeks the lowest combined setup, travel, production, inventory, and expected shortage cost while balancing advance commitments with later flexibility.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Adulyasak, Yossiri; Cordeau, Jean-François; Jans, Raf. (2015). Benders Decomposition for Production Routing Under Demand Uncertainty. Operations Research, 63(4), 851–867. [DOI: 10.1287/opre.2015.1401](https://doi.org/10.1287/opre.2015.1401)

```bibtex
@article{P0030,
  author = {Adulyasak, Yossiri and Cordeau, Jean-Fran{\c{c}}ois and Jans, Raf},
  title = {{Benders Decomposition for Production Routing Under Demand Uncertainty}},
  journal = {Operations Research},
  year = {2015},
  volume = {63},
  number = {4},
  pages = {851--867},
  doi = {10.1287/opre.2015.1401},
  url = {https://doi.org/10.1287/opre.2015.1401}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/opre.2015.1401) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/opre.2015.1401)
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
