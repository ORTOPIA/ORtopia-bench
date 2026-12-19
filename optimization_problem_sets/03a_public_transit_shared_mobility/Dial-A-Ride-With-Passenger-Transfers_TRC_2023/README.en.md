# Dial-a-Ride Service with Interchange and Crowding Perception

**English** · [简体中文](README.md#chinese)

**P0047** · Public Transit and Shared Mobility

**Source paper:** The multi-vehicle dial-a-ride problem with interchange and perceived passenger travel times

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0047 mathematical model, page 1 of 5](assets/mathematical_model_en/page-01.svg)

![P0047 mathematical model, page 2 of 5](assets/mathematical_model_en/page-02.svg)

![P0047 mathematical model, page 3 of 5](assets/mathematical_model_en/page-03.svg)

![P0047 mathematical model, page 4 of 5](assets/mathematical_model_en/page-04.svg)

![P0047 mathematical model, page 5 of 5](assets/mathematical_model_en/page-05.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A dial-a-ride operator routes vehicles to collect and deliver passengers, allowing transfers between vehicles at a common interchange. Vehicle capacity, service windows, and route-duration limits constrain operations. Transfers require coordinated unloading, waiting, and boarding so that passengers can continue their journeys. Crowding increases perceived travel time, so the plan must respect passenger limits on perceived ride duration as well as actual timing requirements. The operator aims to complete all pickups and deliveries at minimum total vehicle travel cost while meeting these service conditions.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Gkiotsalitis, K.; Nikolopoulou, A. (2023). The multi-vehicle dial-a-ride problem with interchange and perceived passenger travel times. Transportation Research Part C: Emerging Technologies, 156, Article 104353. [DOI: 10.1016/j.trc.2023.104353](https://doi.org/10.1016/j.trc.2023.104353)

```bibtex
@article{P0047,
  author = {Gkiotsalitis, K. and Nikolopoulou, A.},
  title = {{The multi-vehicle dial-a-ride problem with interchange and perceived passenger travel times}},
  journal = {Transportation Research Part C: Emerging Technologies},
  year = {2023},
  volume = {156},
  pages = {104353},
  doi = {10.1016/j.trc.2023.104353},
  url = {https://doi.org/10.1016/j.trc.2023.104353}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trc.2023.104353) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trc.2023.104353)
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


### Large passenger and fleet instances

The three large cases schedule 150, 151 and 152 passengers with 50, 51 and 51 vehicles, respectively. Both legs use the same fleet, and the passengers' transfer times link the pickup and delivery schedules. Complete feasible trips establish at least 1,478,100, 1,576,818 and 1,584,417 selectable vehicle–road-arc assignments in these cases. Each counted directed road arc occurs in a feasible schedule that can be assigned to the specified vehicle.

The generator constructs a reference schedule, calibrates the service conditions and solves the final model. These steps share one 3,600-second limit per instance.

<!-- benchmark:standard-submission:start -->
Standard submission: all ten instances of this problem share [solution_template.json](solution_template.json) in the problem directory. In a copy, enter the SHA-256 of the selected instance file and your own decisions. Remove the top-level `template` marker and save as `my_solution.json`. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->
