# Shuttle trips, passenger assignments and station times

**English** · [简体中文](README.md#chinese)

**P0270** · Public Transit and Shared Mobility

**Source paper:** Joint optimization of timetabling, vehicle scheduling, and ride-matching in a flexible multi-type shuttle bus system

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0270 mathematical model, page 1 of 1](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A shuttle operator assigns trips, vehicles, and station arrival and departure times using the current states of idle, stopped, and moving vehicles. Existing passengers remain on their current vehicle and trip, while new passengers cannot board at stops the vehicle has already passed. Capacity, boarding and alighting time, travel-speed bounds, dwell limits, and turnaround requirements constrain the plan. The objective combines new passengers’ waiting time, all passengers’ riding time, and the cost of activated trips.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Wu, Mian; Yu, Chunhui; Ma, Wanjing; An, Kun; Zhong, Zhihua. (2022). Joint optimization of timetabling, vehicle scheduling, and ride-matching in a flexible multi-type shuttle bus system. Transportation Research Part C: Emerging Technologies, 139, Article 103657. [DOI: 10.1016/j.trc.2022.103657](https://doi.org/10.1016/j.trc.2022.103657)

```bibtex
@article{P0270,
  author = {Wu, Mian and Yu, Chunhui and Ma, Wanjing and An, Kun and Zhong, Zhihua},
  title = {{Joint optimization of timetabling, vehicle scheduling, and ride-matching in a flexible multi-type shuttle bus system}},
  journal = {Transportation Research Part C: Emerging Technologies},
  year = {2022},
  volume = {139},
  pages = {103657},
  doi = {10.1016/j.trc.2022.103657},
  url = {https://doi.org/10.1016/j.trc.2022.103657}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trc.2022.103657) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trc.2022.103657)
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


The large tier covers one shared departure window, a three-stop line and one standby fleet. All passenger groups compete for bus capacity. A reference solve calibrates each bus to its observed maximum load. The final dispatch is solved using the remaining time of the same per-case budget. Original passenger assignments, trip events, dwell and wait times are independently replayed. Nonzero original variables are listed in nonzero_values under default_zero_named_v1.
