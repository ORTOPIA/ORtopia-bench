# Shared urban air mobility with vertiport and charging schedules

**English** · [简体中文](README.md#chinese)

**P0161** · Aviation, Railways and Maritime Ports

Energy and Infrastructure. Coordinate vehicle or flight service plans with replenishment plans, choosing charging times, durations, or energy quantities.

**Source paper:** Rolling horizon optimization of urban air mobility (UAM) service with shared riding, vertiport-airspace capacity, and recharge: a mathematical model and efficient heuristic

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0161 mathematical model, page 1 of 2](assets/mathematical_model_en/page-01.svg)

![P0161 mathematical model, page 2 of 2](assets/mathematical_model_en/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

An urban air-mobility operator schedules flights, shared rides, and recharging to provide passenger groups with direct trips or an allowed single stopover. Aircraft depart from and return to their assigned bases, and passengers must depart within acceptable waiting limits. Seating, parking at landing sites, and simultaneous air-route occupancy are restricted, while battery reserves and turnaround requirements must hold. The operator seeks higher net revenue by balancing fares against flight costs and losses from rejecting requests.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Han, Hyeseon; Song, Byung Duk. (2026). Rolling horizon optimization of urban air mobility (UAM) service with shared riding, vertiport-airspace capacity, and recharge: a mathematical model and efficient heuristic. Transportation Research Part E: Logistics and Transportation Review, 206, Article 104548. [DOI: 10.1016/j.tre.2025.104548](https://doi.org/10.1016/j.tre.2025.104548)

```bibtex
@article{P0161,
  author = {Han, Hyeseon and Song, Byung Duk},
  title = {{Rolling horizon optimization of urban air mobility (UAM) service with shared riding, vertiport-airspace capacity, and recharge: a mathematical model and efficient heuristic}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2026},
  volume = {206},
  pages = {104548},
  doi = {10.1016/j.tre.2025.104548},
  url = {https://doi.org/10.1016/j.tre.2025.104548}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.tre.2025.104548) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.tre.2025.104548)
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
