# A truck and multiple drones with flexible stops

**English** · [简体中文](README.md#chinese)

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

![P0191 mathematical model, page 1 of 1](assets/mathematical_model_en/page-01.svg)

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
