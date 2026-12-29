# A truck and multiple drones with flexible stops

**English** · [简体中文](README.zh-CN.md)

**P0191** · Unmanned Aerial Vehicles

Warehousing, Logistics and Supply Chains. Coordinate truck delivery routes or stops with the customers and flight tasks assigned to drones.

**Source paper:** Collaborative truck multi-drone routing and scheduling problem: Package delivery with flexible launch and recovery sites

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0191 mathematical model, page 1 of 2](assets/mathematical_model_en/page-01.svg)

![P0191 mathematical model, page 2 of 2](assets/mathematical_model_en/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A delivery team operates one truck and several drones, with optional stopping sites beyond customer locations. It selects the truck’s stop sequence, assigns customers to truck or drone service, and schedules launches, recoveries, and truck-side service operations. Truck-only customers must be visited by the truck, and every other customer must also be served exactly once. Drone endurance, continuity between consecutive stops, and competing handling operations constrain the plan. The goal is to finish the entire delivery operation as early as possible.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Salama, Mohamed R.; Srinivas, Sharan. (2022). Collaborative truck multi-drone routing and scheduling problem: Package delivery with flexible launch and recovery sites. Transportation Research Part E: Logistics and Transportation Review, 164, Article 102788. [DOI: 10.1016/j.tre.2022.102788](https://doi.org/10.1016/j.tre.2022.102788)

```bibtex
@article{P0191,
  author = {Salama, Mohamed R. and Srinivas, Sharan},
  title = {{Collaborative truck multi-drone routing and scheduling problem: Package delivery with flexible launch and recovery sites}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2022},
  volume = {164},
  pages = {102788},
  doi = {10.1016/j.tre.2022.102788},
  url = {https://doi.org/10.1016/j.tre.2022.102788}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.tre.2022.102788) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.tre.2022.102788)
<!-- benchmark:paper-citation:end -->

| File or directory | Contents |
| --- | --- |
| [mathematical_model.tex](mathematical_model.tex) | Mathematical model |
| [generator.py](generator.py) | Instance generation |
| [data_instances](data_instances/) | Small, medium, large and empirical inputs in the small, medium, large and real directories |
| [problem_description/with_symbols](problem_description/with_symbols) | Symbolic descriptions in Chinese and English |
| [problem_description/without_symbols](problem_description/without_symbols) | Plain-language descriptions in Chinese and English |
| [solver_code](solver_code) | Solvers and feasibility checking |

Run `python generator.py --help` in the problem directory for generation options. Solver code is in `solver_code/`. Use [check_feasibility.py](solver_code/check_feasibility.py) for feasibility checks.


<!-- benchmark:standard-submission:start -->
Run [prepare.py](../../../prepare.py) from the repository root with the problem ID, tier and case ID. Use the returned `solution_template.json`. The script selects a template in the instance directory or `solutions/<tier>/<case>/` before using the [problem template](solution_template.json). Fill in your decisions, keep any instance hash matched to the selected file and remove the `template` flag if present.
<!-- benchmark:standard-submission:end -->
