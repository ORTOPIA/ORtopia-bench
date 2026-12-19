# Electric bus duties, charging and local energy investment

**English** · [简体中文](README.md#chinese)

**P0173** · Public Transit and Shared Mobility

Energy and Infrastructure. Plan charging infrastructure and local energy-system investments jointly with bus service schedules.

**Source paper:** Integrated optimization of charging infrastructure, electric bus scheduling and energy systems

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0173 mathematical model, page 1 of 1](assets/mathematical_model_en/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A bus operator coordinates fixed-trip vehicle duties, terminal and depot charging, and investments in chargers, solar generation, and storage. Vehicle and charging schedules are shared across weather scenarios, while energy supply adapts to solar availability. Battery limits, charger occupancy, site power capacity, and grid-operating requirements must all hold, and buses need replenishment after returning to the depot. The operator balances vehicle and infrastructure investment against expected electricity purchases to reduce total cost.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Najafi, Arsalan; Gao, Kun; Parishwad, Omkar; Tsaousoglou, Georgios; Jin, Sheng; Yi, Wen. (2025). Integrated optimization of charging infrastructure, electric bus scheduling and energy systems. Transportation Research Part D: Transport and Environment, 141, Article 104664. [DOI: 10.1016/j.trd.2025.104664](https://doi.org/10.1016/j.trd.2025.104664)

```bibtex
@article{P0173,
  author = {Najafi, Arsalan and Gao, Kun and Parishwad, Omkar and Tsaousoglou, Georgios and Jin, Sheng and Yi, Wen},
  title = {{Integrated optimization of charging infrastructure, electric bus scheduling and energy systems}},
  journal = {Transportation Research Part D: Transport and Environment},
  year = {2025},
  volume = {141},
  pages = {104664},
  doi = {10.1016/j.trd.2025.104664},
  url = {https://doi.org/10.1016/j.trd.2025.104664}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trd.2025.104664) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trd.2025.104664)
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

One bus timetable and a shared investment plan cover two charging sites. Solar histories differ at the first observed time slot. At each site, charging and discharging can both be chosen at each time in each history, subject to battery capacity, closing energy, grid flow and voltage limits. Large cases use the original `--weather-scenarios` option and retain enough precision to distinguish adjacent irradiance observations.
