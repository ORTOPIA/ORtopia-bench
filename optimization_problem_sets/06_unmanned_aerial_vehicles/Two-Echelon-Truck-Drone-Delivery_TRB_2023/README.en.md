# Two-Echelon Customer Deliveries by Trucks Carrying Drones

**English** · [简体中文](README.md#chinese)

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

![P0072 mathematical model, page 1 of 3](assets/mathematical_model_en/page-01.svg)

![P0072 mathematical model, page 2 of 3](assets/mathematical_model_en/page-02.svg)

![P0072 mathematical model, page 3 of 3](assets/mathematical_model_en/page-03.svg)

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

Road customers share one depot and a bidirectional ring. Each physical truck can serve two neighboring stops in sequence, and the same fleet allocates both drones. The first source model has 3,016,093 variables and 3,037,381 constraints. Submissions accept a packed vector or a full dictionary keyed by the original variable names. The three cases have at least 1,002,528, 1,005,362, 1,008,200 direct decision variables, respectively.

```bash
python generator.py --scale large --truck-network --truck-ring --size 708 --seed 20260721 --time-limit 3600 --out generated/I001
```
