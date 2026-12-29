# Rail Service Recovery with Short Turnbacks and Persistent Passenger Queues

**English** · [简体中文](README.zh-CN.md)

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

![P0092 mathematical model, page 1 of 1](assets/mathematical_model_en/page-01.svg)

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
| [generator.py](generator.py) | Instance generator |
| [data_instances](data_instances/) | Input data by tier and case ID |
| [problem_description/with_symbols](problem_description/with_symbols) | Symbolic descriptions in Chinese and English |
| [problem_description/without_symbols](problem_description/without_symbols) | Plain-language descriptions in Chinese and English |
| [solver_code](solver_code) | Solvers and feasibility checking |

From this problem directory in the repository, run `python generator.py --help` to see the generation options. Published inputs are under `data_instances/` by tier and case ID. Use `solver_code/check_feasibility.py` to check a solution.


<!-- benchmark:standard-submission:start -->
Use the case-specific template under `solutions/<tier>/<case>/` when available. Otherwise, use [solution_template.json](solution_template.json) in the problem directory. Fill in the decisions. If the template includes `instance_sha256`, use the SHA-256 of the selected instance file. Remove the top-level `template` marker before submission.
<!-- benchmark:standard-submission:end -->

## Decisions and verification for large instances

The large instance I002 uses 16 stations and 47 trainsets over 2,201 days. The reference timetables contain 1,267,917 inbound services and 1,267,920 outbound services. Submit each service ID, direction, phase, trainset and dispatch time in `rail_primal`. The checker reconstructs headways, passenger flows, costs and recovery conditions.
