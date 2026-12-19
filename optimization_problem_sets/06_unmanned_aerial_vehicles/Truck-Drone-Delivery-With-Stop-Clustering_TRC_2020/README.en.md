# Truck and Drone Deliveries from Selected Customer Locations

**English** · [简体中文](README.md#chinese)

**P0085** · Unmanned Aerial Vehicles

Warehousing, Logistics and Supply Chains. Coordinate truck delivery routes or stops with the customers and flight tasks assigned to drones.

**Source paper:** Joint optimization of customer location clustering and drone-based routing for last-mile deliveries

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0085 mathematical model, page 1 of 1](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A delivery operator uses one truck carrying drones and must select stops from existing depot and customer locations, choose how many drones to carry, assign customers, and design the truck tour. The truck serves orders at its stops, while drones make return trips to other customers and rejoin the waiting truck. Stop limits, fleet limits, and load-dependent flight distances must hold, with at most one trip per drone at each stop. The objective combines drone deployment, truck travel, and round-trip flight costs.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Salama, Mohamed; Srinivas, Sharan. (2020). Joint optimization of customer location clustering and drone-based routing for last-mile deliveries. Transportation Research Part C: Emerging Technologies, 114, 620–642. [DOI: 10.1016/j.trc.2020.01.019](https://doi.org/10.1016/j.trc.2020.01.019)

```bibtex
@article{P0085,
  author = {Salama, Mohamed and Srinivas, Sharan},
  title = {{Joint optimization of customer location clustering and drone-based routing for last-mile deliveries}},
  journal = {Transportation Research Part C: Emerging Technologies},
  year = {2020},
  volume = {114},
  pages = {620--642},
  doi = {10.1016/j.trc.2020.01.019},
  url = {https://doi.org/10.1016/j.trc.2020.01.019}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trc.2020.01.019) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trc.2020.01.019)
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
