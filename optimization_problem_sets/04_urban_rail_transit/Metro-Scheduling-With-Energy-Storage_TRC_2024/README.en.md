# Metro timetable adjustment, passenger waiting and regenerative energy

**English** · [简体中文](README.md#chinese)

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


The large tier extends the successive trains on the same ten-location line. Trains share service headways, passenger queues and station storage. Every braking and traction train pair has a transfer decision and a physical overlap capacity constraint. Bounded coordinate search returns a feasible timetable.
