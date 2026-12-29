# Metro timetable adjustment, passenger waiting and regenerative energy

**English** · [简体中文](README.zh-CN.md)

**P0360** · Urban Rail Transit

Energy and Infrastructure. Choose regenerative-braking energy allocation and storage use.

**Source paper:** Real-time train regulation in the metro system with energy storage devices: An efficient decomposition algorithm with bound contraction

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0360 mathematical model, page 1 of 2](assets/mathematical_model/page-01.svg)

![P0360 mathematical model, page 2 of 2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A metro operator responds to running and dwell-time disturbances by adjusting train timings and coordinating regenerative braking energy with opposite-direction trains and station storage. Timing affects headways, passenger waiting, boarding, and energy demand; passengers left behind by full trains wait for later services. Safe intervals, sufficient dwell and turnaround time, transfer overlap, storage capacity, and conversion efficiency constrain the plan. The objective balances timetable regularity, passenger waiting, external energy consumption, and the magnitude of operational adjustments.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Li, Shukai; Yuan, Yin; Chen, Zebin; Yang, Lixing; Yu, Chengpu. (2024). Real-time train regulation in the metro system with energy storage devices: An efficient decomposition algorithm with bound contraction. Transportation Research Part C: Emerging Technologies, 159, Article 104493. [DOI: 10.1016/j.trc.2024.104493](https://doi.org/10.1016/j.trc.2024.104493)

```bibtex
@article{P0360,
  author = {Li, Shukai and Yuan, Yin and Chen, Zebin and Yang, Lixing and Yu, Chengpu},
  title = {{Real-time train regulation in the metro system with energy storage devices: An efficient decomposition algorithm with bound contraction}},
  journal = {Transportation Research Part C: Emerging Technologies},
  year = {2024},
  volume = {159},
  pages = {104493},
  doi = {10.1016/j.trc.2024.104493},
  url = {https://doi.org/10.1016/j.trc.2024.104493}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trc.2024.104493) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trc.2024.104493)
<!-- benchmark:paper-citation:end -->

| File or directory | Contents |
| --- | --- |
| [mathematical_model.tex](mathematical_model.tex) | Mathematical model |
| [generator.py](generator.py) | Instance generation |
| [data_instances](data_instances/) | Small, medium, large and empirical inputs in the small, medium, large and real directories |
| [problem_description/with_symbols](problem_description/with_symbols) | Symbolic descriptions in Chinese and English |
| [problem_description/without_symbols](problem_description/without_symbols) | Plain-language descriptions in Chinese and English |
| [solver_code](solver_code) | Solvers and feasibility checking |

Run `python generator.py --help` in the problem directory for generation options. Solver code is in `solver_code/`. Use [check_feasibility.py](solver_code/check_feasibility.py) for feasibility checks.


<!-- benchmark:standard-submission:start -->
Run [prepare.py](../../../prepare.py) from the repository root with the problem ID, tier and case ID. Use the returned `solution_template.json`. The script selects a template in the instance directory or `solutions/<tier>/<case>/` before using the [problem template](solution_template.json). Fill in your decisions, keep any instance hash matched to the selected file and remove the `template` flag if present.
<!-- benchmark:standard-submission:end -->


The large tier extends the successive trains on the same ten-location line. Trains share service headways, passenger queues and station storage. Every braking and traction train pair has a transfer decision and a physical overlap capacity constraint.
