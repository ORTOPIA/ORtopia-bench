# Preparing and Recovering an Intermodal Freight Network

**English** · [简体中文](README.zh-CN.md)

**P0199** · Freight and Delivery

**Source paper:** Evaluating the sustainability and resilience of an intermodal transport network leveraging consolidation strategies

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0199 mathematical model, page 1 of 1](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A freight operator prepares a multimodal network for possible disruptions by sizing fleets and selecting protective measures in advance. After a disruption is known, it adjusts freight flows, recovery actions, vehicle use, consolidation, transfers, and unfulfilled orders. Damaged infrastructure capacity, available vehicles, a common preparation-and-recovery budget, and delivery timing restrict these choices. Recovery can also change travel times. The goal is to minimize advance expenditure plus expected operating costs, including emissions, social impacts, lateness, and unmet demand.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Hasani Goodarzi, Asefeh; Jabbarzadeh, Armin; Fahimnia, Behnam; Paquet, Marc. (2024). Evaluating the sustainability and resilience of an intermodal transport network leveraging consolidation strategies. Transportation Research Part E: Logistics and Transportation Review, 188, Article 103616. [DOI: 10.1016/j.tre.2024.103616](https://doi.org/10.1016/j.tre.2024.103616)

```bibtex
@article{P0199,
  author = {Hasani Goodarzi, Asefeh and Jabbarzadeh, Armin and Fahimnia, Behnam and Paquet, Marc},
  title = {{Evaluating the sustainability and resilience of an intermodal transport network leveraging consolidation strategies}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2024},
  volume = {188},
  pages = {103616},
  doi = {10.1016/j.tre.2024.103616},
  url = {https://doi.org/10.1016/j.tre.2024.103616}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.tre.2024.103616) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.tre.2024.103616)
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


### Large intermodal corridors

The large cases have 709, 710 and 711 freight terminals. Each intermediate terminal originates one order for the final terminal. Road and rail alternate along the corridor, and road bypasses can skip one stop. The normal and disrupted scenarios share the fleet procured before the incident. Across those two scenarios, respectively 1,002,528, 1,005,362 and 1,008,200 physical order shipments can change on reachable downstream arcs.

<!-- benchmark:standard-submission:start -->
Run [prepare.py](../../../prepare.py) from the repository root with the problem ID, tier and case ID. Use the returned `solution_template.json`. The script selects a template in the instance directory or `solutions/<tier>/<case>/` before using the [problem template](solution_template.json). Fill in your decisions, keep any instance hash matched to the selected file and remove the `template` flag if present.
<!-- benchmark:standard-submission:end -->
