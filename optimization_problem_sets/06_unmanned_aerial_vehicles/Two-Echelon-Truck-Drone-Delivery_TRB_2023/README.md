# Two-Echelon Customer Deliveries by Trucks Carrying Drones

**English** · [简体中文](README.zh-CN.md)

**P0072** · Unmanned Aerial Vehicles

Warehousing, Logistics and Supply Chains. Coordinate truck delivery routes or stops with the customers and flight tasks assigned to drones.

**Source paper:** An exact algorithm for the two-echelon vehicle routing problem with drones

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0072 mathematical model, page 1 of 2](assets/mathematical_model_en/page-01.svg)

![P0072 mathematical model, page 2 of 2](assets/mathematical_model_en/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A delivery company sends trucks carrying drones from a common depot. It chooses which customers are served by trucks or drones, assigns drones to trucks, and coordinates truck routes with drone task sequences. Drones must launch from customer locations actually visited by a truck and satisfy round-trip energy requirements. Truck capacity includes cargo, drones, and supporting equipment. Service, launch, and recovery times must fit together within the allowed horizon, with the aim of reducing total truck travel and stopping time.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Zhou, Hang; Qin, Hu; Cheng, Chun; Rousseau, Louis-Martin. (2023). An exact algorithm for the two-echelon vehicle routing problem with drones. Transportation Research Part B: Methodological, 168, 124–150. [DOI: 10.1016/j.trb.2023.01.002](https://doi.org/10.1016/j.trb.2023.01.002)

```bibtex
@article{P0072,
  author = {Zhou, Hang and Qin, Hu and Cheng, Chun and Rousseau, Louis-Martin},
  title = {{An exact algorithm for the two-echelon vehicle routing problem with drones}},
  journal = {Transportation Research Part B: Methodological},
  year = {2023},
  volume = {168},
  pages = {124--150},
  doi = {10.1016/j.trb.2023.01.002},
  url = {https://doi.org/10.1016/j.trb.2023.01.002}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trb.2023.01.002) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trb.2023.01.002)
<!-- benchmark:paper-citation:end -->

| File or directory | Contents |
| --- | --- |
| [paper.pdf](paper.pdf) | Source paper |
| [mathematical_model.tex](mathematical_model.tex) | Mathematical model |
| [generator.py](generator.py) | Instance generator |
| [data_instances](data_instances/) | Input data by tier and case ID |
| [problem_description/with_symbols](problem_description/with_symbols) | Symbolic descriptions in Chinese and English |
| [problem_description/without_symbols](problem_description/without_symbols) | Plain-language descriptions in Chinese and English |
| [solver_code](solver_code) | Solvers and feasibility checking |

From this problem directory in the repository, run `python generator.py --help` to see the generation options. Published inputs are under `data_instances/` by tier and case ID. Use `solver_code/check_feasibility.py` to check a solution.


<!-- benchmark:standard-submission:start -->
Use the case-specific template under `solutions/<tier>/<case>/` when available. Otherwise, use [solution_template.json](solution_template.json) in the problem directory. Fill in the decisions. If the template includes `instance_sha256`, use the SHA-256 of the selected instance file. Remove the top-level `template` marker before submission.
<!-- benchmark:standard-submission:end -->

## Large instance H001

The depot serves 201 customers. Of these, 110 are eligible for drone delivery. Assign the 25 physical drones across 26 trucks, with at most two drones on each truck and at most one owner per drone. Read the travel times and ranges from `data.npz`.
