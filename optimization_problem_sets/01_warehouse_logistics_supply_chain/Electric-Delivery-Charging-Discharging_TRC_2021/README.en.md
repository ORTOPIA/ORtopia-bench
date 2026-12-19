# Electric-Vehicle Deliveries with Time-Dependent Charging and Discharging

**English** · [简体中文](README.md#chinese)

**P0363** · Warehousing, Logistics and Supply Chains

Energy and Infrastructure. Schedule vehicle charging and energy export under time-of-use electricity prices.

**Source paper:** Electric vehicle routing with charging/discharging under time-variant electricity prices

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0363 mathematical model, page 1 of 2](assets/mathematical_model/page-01.svg)

![P0363 mathematical model, page 2 of 2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A delivery operator combines electric-vehicle routing with daytime charging and discharging under time-varying purchase and sale prices. Vehicles leave fully charged and loaded, serve customers within time windows, and respect payload, battery, and travel-to-charging timing limits. Energy must be conserved along each route and remain within battery bounds throughout every charging period. The objective minimizes daytime electricity purchases less sales revenue, plus the overnight energy needed to restore full batteries after vehicles return and finish their daytime activities.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Lin, Bo; Ghaddar, Bissan; Nathwani, Jatin. (2021). Electric vehicle routing with charging/discharging under time-variant electricity prices. Transportation Research Part C: Emerging Technologies, 130, Article 103285. [DOI: 10.1016/j.trc.2021.103285](https://doi.org/10.1016/j.trc.2021.103285)

```bibtex
@article{P0363,
  author = {Lin, Bo and Ghaddar, Bissan and Nathwani, Jatin},
  title = {{Electric vehicle routing with charging/discharging under time-variant electricity prices}},
  journal = {Transportation Research Part C: Emerging Technologies},
  year = {2021},
  volume = {130},
  pages = {103285},
  doi = {10.1016/j.trc.2021.103285},
  url = {https://doi.org/10.1016/j.trc.2021.103285}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trc.2021.103285) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trc.2021.103285)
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


The large tier retains customer time windows, payload, vehicle charge and period-specific charging and discharging on one delivery corridor. The size option controls customer count, --periods sets energy-trading resolution, and --charging-stations sets the number of public chargers. Adjacent SOC recurrences implement the original prefix bounds. Every original decision, charging interval and selected travel arc is replayed independently. The default_zero_named_v1 decision map lists its nonzero original coordinates in nonzero_values.
