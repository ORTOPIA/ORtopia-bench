# Rail Service Recovery with Short Turnbacks and Persistent Passenger Queues

**English** · [简体中文](README.md#chinese)

**P0092** · Urban Rail Transit

**Source paper:** Adaptive rescheduling of rail transit services with short-turnings under disruptions via a multi-agent deep reinforcement learning approach

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0092 mathematical model, page 1 of 2](assets/mathematical_model_en/page-01.svg)

![P0092 mathematical model, page 2 of 2](assets/mathematical_model_en/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

After a rail disruption, the operator schedules short-turn services, full-line recovery, departures, and physical train assignments. Services must avoid the blocked section and respect turning-facility occupancy, train availability, and safety headways. Platform queues and onboard destinations are carried forward explicitly, with passengers left waiting when capacity is insufficient. Recovery must meet the prescribed normal-service reference without erasing residual queues. The objective combines passenger waiting, energy, operating, and short-turning costs during the recovery period.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Ying, Chengshuo; Chow, Andy H.F.; Yan, Yimo; Kuo, Yong-Hong; Wang, Shouyang. (2024). Adaptive rescheduling of rail transit services with short-turnings under disruptions via a multi-agent deep reinforcement learning approach. Transportation Research Part B: Methodological, 188, Article 103067. [DOI: 10.1016/j.trb.2024.103067](https://doi.org/10.1016/j.trb.2024.103067)

```bibtex
@article{P0092,
  author = {Ying, Chengshuo and Chow, Andy H.F. and Yan, Yimo and Kuo, Yong-Hong and Wang, Shouyang},
  title = {{Adaptive rescheduling of rail transit services with short-turnings under disruptions via a multi-agent deep reinforcement learning approach}},
  journal = {Transportation Research Part B: Methodological},
  year = {2024},
  volume = {188},
  pages = {103067},
  doi = {10.1016/j.trb.2024.103067},
  url = {https://doi.org/10.1016/j.trb.2024.103067}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trb.2024.103067) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trb.2024.103067)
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

The large cases extend the same 16-station line and 47 trainsets to a continuous track renewal. Both trainsets and waiting passengers carry through each day until each direction recovers the original reference timetable. Two of the four travel markets cross the closed section. Use `--scale large --size 4 --outage-days 2200` for the first case size. Submit actual service departure times, vehicles and phases in `rail_primal`. The checker replays demand, operating costs and both recovery conditions. The direct count covers service headways that actually differ between two feasible timetables.
