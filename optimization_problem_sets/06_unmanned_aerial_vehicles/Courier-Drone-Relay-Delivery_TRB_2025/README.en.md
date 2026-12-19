# Order Acceptance and Relay Delivery by Couriers and Drones

**English** · [简体中文](README.md#chinese)

**P0010** · Unmanned Aerial Vehicles

Warehousing, Logistics and Supply Chains. Choose which orders to accept and schedule handovers between couriers and drones.

**Source paper:** Column-and-row generation based exact algorithm for relay-based on-demand delivery systems

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0010 mathematical model, page 1 of 3](assets/mathematical_model_en/page-01.svg)

![P0010 mathematical model, page 2 of 3](assets/mathematical_model_en/page-02.svg)

![P0010 mathematical model, page 3 of 3](assets/mathematical_model_en/page-03.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A delivery platform selects orders from an already arrived batch and coordinates relay service between couriers and drones. It chooses pickup and delivery operations, links them through transfer stations, sequences courier work, and synchronizes drone departures and arrivals with handovers. Resource release times, order deadlines, courier travel budgets, and remaining drone flight capacity constrain the plan. Couriers complete operations sequentially, and each drone can handle at most one relay in the batch. The objective is to maximize accepted-order revenue after subtracting courier and drone transport costs.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

He, Xueting; Zhen, Lu. (2025). Column-and-row generation based exact algorithm for relay-based on-demand delivery systems. Transportation Research Part B: Methodological, 196, Article 103223. [DOI: 10.1016/j.trb.2025.103223](https://doi.org/10.1016/j.trb.2025.103223)

```bibtex
@article{P0010,
  author = {He, Xueting and Zhen, Lu},
  title = {{Column-and-row generation based exact algorithm for relay-based on-demand delivery systems}},
  journal = {Transportation Research Part B: Methodological},
  year = {2025},
  volume = {196},
  pages = {103223},
  doi = {10.1016/j.trb.2025.103223},
  url = {https://doi.org/10.1016/j.trb.2025.103223}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trb.2025.103223) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trb.2025.103223)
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

## Million-variable large instances

A courier chooses the delivery task following a pickup. Two couriers may exchange delivery tasks while the drones carry their original parcels. The three cases have at least 1,050,804, 1,114,048, 1,179,780 direct decision variables, respectively.

```bash
python generator.py --scale large --relay-wave --size 102 --seed 20260101 --time-limit 3600 --out generated/I001
```
