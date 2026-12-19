# Multi-trip electric demand-responsive transit with opportunity charging

**English** · [简体中文](README.md#chinese)

**P0152** · Public Transit and Shared Mobility

Energy and Infrastructure. Coordinate vehicle or flight service plans with replenishment plans, choosing charging times, durations, or energy quantities.

**Source paper:** Electric demand-responsive transit routing with opportunity charging strategy

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0152 mathematical model, page 1 of 4](assets/mathematical_model_en/page-01.svg)

![P0152 mathematical model, page 2 of 4](assets/mathematical_model_en/page-02.svg)

![P0152 mathematical model, page 3 of 4](assets/mathematical_model_en/page-03.svg)

![P0152 mathematical model, page 4 of 4](assets/mathematical_model_en/page-04.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A demand-responsive electric transit operator plans multiple pickup trips, grouping passengers whose destinations match the trip’s terminal depot. Decisions cover vehicle deployment, routes, pickup times, between-trip waiting, and opportunity charging. Every request must be served within seating, battery, charging-availability, and trip-connection requirements, with energy use affected by passenger weight. The operator balances vehicle and trip activation costs, deviations from requested pickup times, driving costs, and charging costs.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Li, Xin; Huang, Jingou; Guan, Yu; Li, Yanhao; Yuan, Yun. (2022). Electric demand-responsive transit routing with opportunity charging strategy. Transportation Research Part D: Transport and Environment, 110, Article 103427. [DOI: 10.1016/j.trd.2022.103427](https://doi.org/10.1016/j.trd.2022.103427)

```bibtex
@article{P0152,
  author = {Li, Xin and Huang, Jingou and Guan, Yu and Li, Yanhao and Yuan, Yun},
  title = {{Electric demand-responsive transit routing with opportunity charging strategy}},
  journal = {Transportation Research Part D: Transport and Environment},
  year = {2022},
  volume = {110},
  pages = {103427},
  doi = {10.1016/j.trd.2022.103427},
  url = {https://doi.org/10.1016/j.trd.2022.103427}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trd.2022.103427) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trd.2022.103427)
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
