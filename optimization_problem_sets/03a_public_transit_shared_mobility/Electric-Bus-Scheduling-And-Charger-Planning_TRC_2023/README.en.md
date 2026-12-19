# Multi-Depot Electric Bus Connections and Charging Infrastructure

**English** · [简体中文](README.md#chinese)

**P0124** · Public Transit and Shared Mobility

Energy and Infrastructure. Plan bus charging infrastructure by choosing charger equipment, quantities, or locations.

**Source paper:** Electric bus fleet scheduling under travel time and energy consumption uncertainty

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0124 mathematical model, page 1 of 3](assets/mathematical_model_en/page-01.svg)

![P0124 mathematical model, page 2 of 3](assets/mathematical_model_en/page-02.svg)

![P0124 mathematical model, page 3 of 3](assets/mathematical_model_en/page-03.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

An electric-bus operator links prescribed service trips into duties for compatible vehicle types while selecting charging stations and plug counts. Buses may detour, wait, and recharge between trips, provided they can reach subsequent duties and remain within battery limits. Charging occupies plugs throughout every affected time period, and departures and returns must balance at depots. Using the supplied travel times and energy requirements, the operator minimizes vehicle, running, charging, and amortized infrastructure costs.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Avishan, Farzad; Yanıkoğlu, İhsan; Alwesabi, Yaseen. (2023). Electric bus fleet scheduling under travel time and energy consumption uncertainty. Transportation Research Part C: Emerging Technologies, 156, Article 104357. [DOI: 10.1016/j.trc.2023.104357](https://doi.org/10.1016/j.trc.2023.104357)

```bibtex
@article{P0124,
  author = {Avishan, Farzad and Yan{\i}ko{\u{g}}lu, {\.{I}}hsan and Alwesabi, Yaseen},
  title = {{Electric bus fleet scheduling under travel time and energy consumption uncertainty}},
  journal = {Transportation Research Part C: Emerging Technologies},
  year = {2023},
  volume = {156},
  pages = {104357},
  doi = {10.1016/j.trc.2023.104357},
  url = {https://doi.org/10.1016/j.trc.2023.104357}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trc.2023.104357) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trc.2023.104357)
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
