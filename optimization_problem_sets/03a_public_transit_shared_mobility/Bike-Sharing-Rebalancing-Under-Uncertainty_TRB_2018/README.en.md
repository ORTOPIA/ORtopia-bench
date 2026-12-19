# Shared-bicycle rebalancing with uncertain demand

**English** · [简体中文](README.md#chinese)

**P0068** · Public Transit and Shared Mobility

**Source paper:** The Bike sharing Rebalancing Problem with Stochastic Demands

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0068 mathematical model, page 1 of 1](assets/mathematical_model_en/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A bike-sharing operator redistributes bicycles among stations using a depot and rebalancing vehicles. Because demand is uncertain, it first selects common routes and then adjusts carried loads and station transfers for different demand scenarios. Vehicle capacity limits the loads, while existing bicycles, empty docks, and permitted tolerances restrict departures from each station's target transfer. The operator seeks to reduce travel costs together with the expected penalty for missing the target rebalancing quantities.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Dell’Amico, Mauro; Iori, Manuel; Novellani, Stefano; Subramanian, Anand. (2018). The Bike sharing Rebalancing Problem with Stochastic Demands. Transportation Research Part B: Methodological, 118, 362–380. [DOI: 10.1016/j.trb.2018.10.015](https://doi.org/10.1016/j.trb.2018.10.015)

```bibtex
@article{P0068,
  author = {Dell'Amico, Mauro and Iori, Manuel and Novellani, Stefano and Subramanian, Anand},
  title = {{The Bike sharing Rebalancing Problem with Stochastic Demands}},
  journal = {Transportation Research Part B: Methodological},
  year = {2018},
  volume = {118},
  pages = {362--380},
  doi = {10.1016/j.trb.2018.10.015},
  url = {https://doi.org/10.1016/j.trb.2018.10.015}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trb.2018.10.015) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trb.2018.10.015)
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
