# A Shared Train Timetable under Variable Passenger Demand

**English** · [简体中文](README.md#chinese)

**P0412** · Urban Rail Transit

**Source paper:** Train timetabling in rail transit network under uncertain and dynamic demand using Advanced and Adaptive NSGA-II

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0412 mathematical model, page 1 of 2](assets/mathematical_model/page-01.svg)

![P0412 mathematical model, page 2 of 2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A rail operator designs one timetable for several possible demand scenarios, choosing service counts and departure times for each line. Within each scenario, passengers arrive, board, alight, and walk to transfers. Limited train capacity leaves some passengers waiting, and late transfer arrivals also contribute to terminal waiting. The timetable must respect service-count and headway requirements while preserving every passenger’s recorded location. The objective balances operating costs against expected passenger waiting across the demand scenarios.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Han, Zhenyu; Han, Baoming; Li, Dewei; Ning, Shangbin; Yang, Ruixia; Yin, Yonghao. (2021). Train timetabling in rail transit network under uncertain and dynamic demand using Advanced and Adaptive NSGA-II. Transportation Research Part B: Methodological, 154, 65–99. [DOI: 10.1016/j.trb.2021.10.002](https://doi.org/10.1016/j.trb.2021.10.002)

```bibtex
@article{P0412,
  author = {Han, Zhenyu and Han, Baoming and Li, Dewei and Ning, Shangbin and Yang, Ruixia and Yin, Yonghao},
  title = {{Train timetabling in rail transit network under uncertain and dynamic demand using Advanced and Adaptive NSGA-II}},
  journal = {Transportation Research Part B: Methodological},
  year = {2021},
  volume = {154},
  pages = {65--99},
  doi = {10.1016/j.trb.2021.10.002},
  url = {https://doi.org/10.1016/j.trb.2021.10.002}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trb.2021.10.002) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trb.2021.10.002)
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
