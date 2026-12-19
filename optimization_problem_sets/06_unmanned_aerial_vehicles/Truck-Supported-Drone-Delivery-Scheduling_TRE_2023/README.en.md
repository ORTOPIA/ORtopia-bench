# Coordinated deliveries by multiple trucks and drones

**English** · [简体中文](README.md#chinese)

**P0189** · Unmanned Aerial Vehicles

Warehousing, Logistics and Supply Chains. Coordinate truck delivery routes or stops with the customers and flight tasks assigned to drones.

**Source paper:** Scheduling trucks and drones for cooperative deliveries

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0189 mathematical model, page 1 of 2](assets/mathematical_model_en/page-01.svg)

![P0189 mathematical model, page 2 of 2](assets/mathematical_model_en/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A logistics company coordinates several truck teams, each carrying drones, while every customer receives delivery by drone. It chooses which teams to activate, truck routes, drone assignments, and launch and recovery arrangements. Each customer must be served exactly once, truck loads must remain within capacity, and truck movements must be synchronized with drone departures and returns. Individual flights are already assumed to have sufficient battery endurance. The aim is to minimize team activation, road travel, flying, and late-delivery costs.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Gao, Jiajing; Zhen, Lu; Laporte, Gilbert; He, Xueting. (2023). Scheduling trucks and drones for cooperative deliveries. Transportation Research Part E: Logistics and Transportation Review, 178, Article 103267. [DOI: 10.1016/j.tre.2023.103267](https://doi.org/10.1016/j.tre.2023.103267)

```bibtex
@article{P0189,
  author = {Gao, Jiajing and Zhen, Lu and Laporte, Gilbert and He, Xueting},
  title = {{Scheduling trucks and drones for cooperative deliveries}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2023},
  volume = {178},
  pages = {103267},
  doi = {10.1016/j.tre.2023.103267},
  url = {https://doi.org/10.1016/j.tre.2023.103267}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.tre.2023.103267) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.tre.2023.103267)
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
