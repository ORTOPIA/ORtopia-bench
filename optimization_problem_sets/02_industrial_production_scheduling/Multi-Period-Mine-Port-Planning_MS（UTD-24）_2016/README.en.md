# Mine-plan selection and ore delivery to ports over multiple periods

**English** · [简体中文](README.md#chinese)

**P0215** · Industrial Production and Scheduling

Warehousing, Logistics and Supply Chains. Allocate ore from different mines and size classes to port products in each period.

**Source paper:** A Decomposition-Based Algorithm for Scheduling of Open-Pit Networks Over Multiple Time Periods

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0215 mathematical model, page 1 of 1](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A mining company selects one existing production plan for each mine and routes ore of different sizes by rail to port products. Candidate outputs, compositions, and values are already supplied; internal extraction activities are not redesigned. Shipments must follow the specified production-to-transport timing rules, applicable output accounting, and port-period capacities. Product mixtures are evaluated for deviations above or below quality ranges. The objective trades off selected-plan value against quality-deviation costs.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Blom, Michelle L.; Pearce, Adrian R.; Stuckey, Peter J. (2016). A Decomposition-Based Algorithm for the Scheduling of Open-Pit Networks Over Multiple Time Periods. Management Science, 62(10), 3059–3084. [DOI: 10.1287/mnsc.2015.2284](https://doi.org/10.1287/mnsc.2015.2284)

```bibtex
@article{P0215,
  author = {Blom, Michelle L. and Pearce, Adrian R. and Stuckey, Peter J.},
  title = {{A Decomposition-Based Algorithm for the Scheduling of Open-Pit Networks Over Multiple Time Periods}},
  journal = {Management Science},
  year = {2016},
  volume = {62},
  number = {10},
  pages = {3059--3084},
  doi = {10.1287/mnsc.2015.2284},
  url = {https://doi.org/10.1287/mnsc.2015.2284}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/mnsc.2015.2284) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/mnsc.2015.2284) · [INFORMS publisher](https://pubsonline.informs.org/doi/10.1287/mnsc.2015.2284) · [researchmgt.monash.edu](https://researchmgt.monash.edu/ws/portalfiles/portal/274842646/271022932_oa.pdf)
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
