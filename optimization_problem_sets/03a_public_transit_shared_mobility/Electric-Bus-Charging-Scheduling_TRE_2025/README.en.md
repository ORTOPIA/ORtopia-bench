# Scheduling Electric Bus Trips and Full Recharges at Time-Varying Prices

**English** · [简体中文](README.md#chinese)

**P0348** · Public Transit and Shared Mobility

Energy and Infrastructure. Coordinate vehicle or flight service plans with replenishment plans, choosing charging times, durations, or energy quantities.

**Source paper:** Optimization of electric bus vehicle scheduling and charging strategies under Time-of-Use electricity price

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0348 mathematical model, page 1 of 2](assets/mathematical_model_en/page-01.svg)

![P0348 mathematical model, page 2 of 2](assets/mathematical_model_en/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A bus operator must cover trips with fixed start and finish times using a limited electric fleet. It links trips into vehicle duties and schedules charging visits while accounting for service energy, deadheading energy, and a post-trip safety reserve. Vehicles start fully charged, and each charging visit begins immediately on arrival and restores a full battery before subsequent service. Charges spanning tariff periods incur the corresponding rates. The objective minimizes daily vehicle costs and actual charging expenditure while completing every trip.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Lu, Zhaoyang; Xing, Tianyi; Li, Yanfeng. (2025). Optimization of electric bus vehicle scheduling and charging strategies under Time-of-Use electricity price. Transportation Research Part E: Logistics and Transportation Review, 196, Article 104021. [DOI: 10.1016/j.tre.2025.104021](https://doi.org/10.1016/j.tre.2025.104021)

```bibtex
@article{P0348,
  author = {Lu, Zhaoyang and Xing, Tianyi and Li, Yanfeng},
  title = {{Optimization of electric bus vehicle scheduling and charging strategies under Time-of-Use electricity price}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2025},
  volume = {196},
  pages = {104021},
  doi = {10.1016/j.tre.2025.104021},
  url = {https://doi.org/10.1016/j.tre.2025.104021}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.tre.2025.104021) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.tre.2025.104021)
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


The large tier runs two waves of simultaneous trips with one shared bus fleet. Each first-wave trip charges at its designated copy before its next duty. Original times, battery states, tariff integrals and connectivity flow are checked. The published decision vector uses default_zero_named_v1. Its nonzero_values map gives the nonzero original coordinates and every omitted registered coordinate is zero. The checker also accepts a complete original variable map or the original ordered vector.
