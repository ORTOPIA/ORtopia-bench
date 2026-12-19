# Assigning Air Cargo to Given Paths and Recording Unmet Demand

**English** · [简体中文](README.md#chinese)

**P0411** · Warehousing, Logistics and Supply Chains

**Source paper:** Integrated aircraft tail assignment and cargo routing problem with through cargo consideration

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0411 mathematical model, page 1 of 1](assets/mathematical_model_en/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

An air-cargo manager allocates order quantities to a shared set of predetermined paths over existing flight legs. Orders may be split across several paths, and some demand may remain unfulfilled. Shipments on different paths compete for the capacities of the flight legs they use. Unit revenues, path transport costs, and penalties for unfulfilled demand are given. The manager chooses which quantities to carry and where to route them in order to maximize net revenue after transport costs and unmet-demand penalties.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Xiao, Fan; Guo, Siqi; Huang, Lin; Huang, Lei; Liang, Zhe. (2022). Integrated aircraft tail assignment and cargo routing problem with through cargo consideration. Transportation Research Part B: Methodological, 162, 328–351. [DOI: 10.1016/j.trb.2022.06.005](https://doi.org/10.1016/j.trb.2022.06.005)

```bibtex
@article{P0411,
  author = {Xiao, Fan and Guo, Siqi and Huang, Lin and Huang, Lei and Liang, Zhe},
  title = {{Integrated aircraft tail assignment and cargo routing problem with through cargo consideration}},
  journal = {Transportation Research Part B: Methodological},
  year = {2022},
  volume = {162},
  pages = {328--351},
  doi = {10.1016/j.trb.2022.06.005},
  url = {https://doi.org/10.1016/j.trb.2022.06.005}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trb.2022.06.005) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trb.2022.06.005)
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
