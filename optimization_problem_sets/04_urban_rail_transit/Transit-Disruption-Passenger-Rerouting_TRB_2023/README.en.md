# Passenger Route Recommendations during Transit Disruptions

**English** · [简体中文](README.md#chinese)

**P0077** · Urban Rail Transit

Urban Road Transport. Passenger rerouting after rail disruptions includes bus alternatives and allocation of passenger flows to those routes.

**Source paper:** Robust path recommendations during public transit disruptions under demand uncertainty

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0077 mathematical model, page 1 of 1](assets/mathematical_model_en/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

During an extended public transit disruption, the operator recommends alternative paths and assigns passenger shares for each departure period and origin–destination pair. Actual demand can differ from forecasts, subject to individual demand bounds, period totals, and an overall uncertainty description. Every passenger group must be fully distributed across its available paths. Using fixed reference flows and marginal travel costs, the operator seeks the lowest overall travel-time assessment while accounting for the specified demand uncertainty.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Mo, Baichuan; Koutsopoulos, Haris N.; Shen, Zuo-Jun Max; Zhao, Jinhua. (2023). Robust path recommendations during public transit disruptions under demand uncertainty. Transportation Research Part B: Methodological, 169, 82–107. [DOI: 10.1016/j.trb.2023.02.004](https://doi.org/10.1016/j.trb.2023.02.004)

```bibtex
@article{P0077,
  author = {Mo, Baichuan and Koutsopoulos, Haris N. and Shen, Zuo-Jun Max and Zhao, Jinhua},
  title = {{Robust path recommendations during public transit disruptions under demand uncertainty}},
  journal = {Transportation Research Part B: Methodological},
  year = {2023},
  volume = {169},
  pages = {82--107},
  doi = {10.1016/j.trb.2023.02.004},
  url = {https://doi.org/10.1016/j.trb.2023.02.004}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trb.2023.02.004) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trb.2023.02.004)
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

Each origin–destination pair chooses rail, bus and transfer shares for morning, midday and evening. A single demand uncertainty set couples all routes. The decision count covers OD, period and mode choices. Inputs with `route_share_layout` use `route_share_primal` and a numeric `objective`. The string holds the shares and all robust dual values in original `share_names` order as little-endian float64, compressed with zlib and encoded in Base64. Verification covers every route simplex, demand constraint and the common norm.
