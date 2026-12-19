# Allocating Rail Vehicles and Minute-by-Minute Services

**English** · [简体中文](README.md#chinese)

**P0409** · Urban Rail Transit

**Source paper:** Integrated optimization of rolling stock allocation and train timetables for urban rail transit networks: A benders decomposition approach

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0409 mathematical model, page 1 of 1](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A rail operator allocates vehicles from two depots to two lines and schedules departures, arrivals, waits, turnarounds, and depot movements at minute resolution. Depot capacities and line allocations limit vehicles operating away from each depot, and the plan must restore initial depot inventories by its end. Service departures and arrivals also satisfy minimum headways and operating cutoffs. The operator trades vehicle investment costs against deviations from target service frequencies in each period, seeking the least-cost fleet and timetable arrangement.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Yin, Jiateng; Pu, Fan; Yang, Lixing; D’Ariano, Andrea; Wang, Zhouhong. (2023). Integrated optimization of rolling stock allocation and train timetables for urban rail transit networks: A benders decomposition approach. Transportation Research Part B: Methodological, 176, Article 102815. [DOI: 10.1016/j.trb.2023.102815](https://doi.org/10.1016/j.trb.2023.102815)

```bibtex
@article{P0409,
  author = {Yin, Jiateng and Pu, Fan and Yang, Lixing and D'Ariano, Andrea and Wang, Zhouhong},
  title = {{Integrated optimization of rolling stock allocation and train timetables for urban rail transit networks: A benders decomposition approach}},
  journal = {Transportation Research Part B: Methodological},
  year = {2023},
  volume = {176},
  pages = {102815},
  doi = {10.1016/j.trb.2023.102815},
  url = {https://doi.org/10.1016/j.trb.2023.102815}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trb.2023.102815) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trb.2023.102815)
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

The large instances schedule 100 to 102 lines over 17 hours with one-minute steps and two shared depots. The solver differences the cumulative depot inventory equations between successive minutes. Validation rechecks the original cumulative equations. An operated line needs at least one vehicle. An unserved line incurs every target-frequency penalty in both directions. Summing the smaller cost on each line gives an independent objective lower bound.
