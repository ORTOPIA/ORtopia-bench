# Drone charging-relay network design

**English** · [简体中文](README.md#chinese)

**P0164** · Unmanned Aerial Vehicles

Energy and Infrastructure. Select intermediate charging stations from candidate locations to form a flight-reachable replenishment network.

**Source paper:** Point-to-point drone-based delivery network design with intermediate charging stations

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0164 mathematical model, page 1 of 1](assets/mathematical_model_en/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A drone operator designs a relay-charging network extending from existing hubs to cover every demand location. It selects candidate stations and connects the terminal stations serving demand to a hub through feasible flight links. Each link must meet flight-range and obstacle-clearance requirements, and demand must lie within a connected terminal’s service radius. Intermediate stations used by those connections must also be opened. The design balances connection length against the number of stations required.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Pinto, Roberto; Lagorio, Alexandra. (2022). Point-to-point drone-based delivery network design with intermediate charging stations. Transportation Research Part C: Emerging Technologies, 135, Article 103506. [DOI: 10.1016/j.trc.2021.103506](https://doi.org/10.1016/j.trc.2021.103506)

```bibtex
@article{P0164,
  author = {Pinto, Roberto and Lagorio, Alexandra},
  title = {{Point-to-point drone-based delivery network design with intermediate charging stations}},
  journal = {Transportation Research Part C: Emerging Technologies},
  year = {2022},
  volume = {135},
  pages = {103506},
  doi = {10.1016/j.trc.2021.103506},
  url = {https://doi.org/10.1016/j.trc.2021.103506}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trc.2021.103506) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trc.2021.103506)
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

The three large instances contain 709, 710 and 711 delivery zones. All routes start at a single hub and share a chain of relay stations. A route to a zone’s service terminal can enter the chain at earlier relay stations. The source generator determines the candidate stations, coverage of the local terminals, reachable arcs and distances. Use `--sparse-coverage --size` to set the zone count and record each station’s covered customers.


<!-- benchmark:standard-submission:start -->
Standard submission: all ten instances of this problem share [solution_template.json](solution_template.json) in the problem directory. In a copy, enter the SHA-256 of the selected instance file and your own decisions. Remove the top-level `template` marker and save as `my_solution.json`. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->
