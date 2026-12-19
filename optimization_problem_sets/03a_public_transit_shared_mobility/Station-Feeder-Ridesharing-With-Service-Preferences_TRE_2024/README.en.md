# First-Mile Ride Sharing with Passenger Service Preferences

**English** · [简体中文](README.md#chinese)

**P0081** · Public Transit and Shared Mobility

**Source paper:** A math-heuristic and exact algorithm for first-mile ridesharing problem with passenger service quality preferences

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0081 mathematical model, page 1 of 1](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A ridesharing platform selects vehicles, passenger groups, pickup sequences, and timings to bring every request to the same station. Each request is served once, vehicle seating capacity cannot be exceeded, and readiness, earliest pickup, and latest arrival requirements must hold. Passengers also specify acceptable ride durations and numbers of fellow travelers. Exceeding these preferences incurs penalties, with higher rates for priority passengers. The platform minimizes driving and vehicle-use costs together with these service-quality penalties.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

He, Ping; Jin, Jian Gang; Trépanier, Martin; Schulte, Frederik. (2024). A math-heuristic and exact algorithm for first-mile ridesharing problem with passenger service quality preferences. Transportation Research Part E: Logistics and Transportation Review, 192, Article 103749. [DOI: 10.1016/j.tre.2024.103749](https://doi.org/10.1016/j.tre.2024.103749)

```bibtex
@article{P0081,
  author = {He, Ping and Jin, Jian Gang and Tr{\'{e}}panier, Martin and Schulte, Frederik},
  title = {{A math-heuristic and exact algorithm for first-mile ridesharing problem with passenger service quality preferences}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2024},
  volume = {192},
  pages = {103749},
  doi = {10.1016/j.tre.2024.103749},
  url = {https://doi.org/10.1016/j.tre.2024.103749}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.tre.2024.103749) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.tre.2024.103749)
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

## Decisions and verification for large instances

The three-seat feeders share a depot and a destination station. Every vehicle can carry any singleton rider with any two-person family and collect them in either order. With K vehicles and K requests of each size this yields at least 2K³ changeable directed vehicle pickup arcs. Submit the full `feeder_schedule`; the checker verifies capacities, pickup windows, station arrival times and ridesharing costs.
