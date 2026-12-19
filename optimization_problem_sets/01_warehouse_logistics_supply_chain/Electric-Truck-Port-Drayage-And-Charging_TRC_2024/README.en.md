# Depot–Port Electric Truck Trips and Charging

**English** · [简体中文](README.md#chinese)

**P0163** · Warehousing, Logistics and Supply Chains

Energy and Infrastructure. Coordinate vehicle or flight service plans with replenishment plans, choosing charging times, durations, or energy quantities.

**Source paper:** Toward efficient transportation electrification of heavy-duty trucks: Joint scheduling of truck routing and charging

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0163 mathematical model, page 1 of 2](assets/mathematical_model/page-01.svg)

![P0163 mathematical model, page 2 of 2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

An electric-truck operator transports all full-load cargo units between each truck’s assigned warehouse and port. It chooses round-trip paths, departures, and charging stops, with at most one cargo unit per trip and different energy use for loaded and empty travel. Trucks must return to their own warehouses, respect availability and planning deadlines, and maintain battery continuity across trips. Limited charging spaces must be shared. The objective combines driver labor, time-dependent charging costs, and product-lateness penalties.
<!-- benchmark:scenario-summary:end -->


The principal depot–port movement has 1,000, 1,001 or 1,002 trucks and the same number of individual outbound container bookings with due dates and late penalties. First-trip truck–booking assignments alone provide 1,000,000, 1,002,001 and 1,004,004 selectable variables. A second port also has inbound traffic, and the fleet shares roads and finite chargers. The original assignment, route and charging search yields a feasible schedule. Full replay verifies travel, state of charge, plug occupancy and exactly one delivery of each unit.

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Bragin, Mikhail A.; Ye, Zuzhao; Yu, Nanpeng. (2024). Toward efficient transportation electrification of heavy-duty trucks: Joint scheduling of truck routing and charging. Transportation Research Part C: Emerging Technologies, 160, Article 104494. [DOI: 10.1016/j.trc.2024.104494](https://doi.org/10.1016/j.trc.2024.104494)

```bibtex
@article{P0163,
  author = {Bragin, Mikhail A. and Ye, Zuzhao and Yu, Nanpeng},
  title = {{Toward efficient transportation electrification of heavy-duty trucks: Joint scheduling of truck routing and charging}},
  journal = {Transportation Research Part C: Emerging Technologies},
  year = {2024},
  volume = {160},
  pages = {104494},
  doi = {10.1016/j.trc.2024.104494},
  url = {https://doi.org/10.1016/j.trc.2024.104494}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trc.2024.104494) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trc.2024.104494)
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
