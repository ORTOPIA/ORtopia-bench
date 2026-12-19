# Aircraft Route Recovery with Cancellations and Airport Capacity

**English** · [简体中文](README.md#chinese)

**P0046** · Aviation, Railways and Maritime Ports

**Source paper:** A column generation-based heuristic for aircraft recovery problem with airport capacity constraints and maintenance flexibility

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0046 mathematical model, page 1 of 1](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

After an operational disruption, an airline chooses recovery paths for available aircraft and decides which affected flights to cancel. Each flight must be operated once by a selected path or canceled, and each aircraft can receive at most one path. The chosen paths must jointly respect airport time-slot and resource capacities, aircraft ground-stay requirements, and maintenance-coverage limits. Timings and operational details are already included in the candidate paths. The airline seeks the lowest combined cost of its selected recovery assignments and flight cancellations.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Liang, Zhe; Xiao, Fan; Qian, Xiongwen; Zhou, Lei; Jin, Xianfei; Lu, Xuehua; Karichery, Sureshan. (2018). A column generation-based heuristic for aircraft recovery problem with airport capacity constraints and maintenance flexibility. Transportation Research Part B: Methodological, 113, 70–90. [DOI: 10.1016/j.trb.2018.05.007](https://doi.org/10.1016/j.trb.2018.05.007)

```bibtex
@article{P0046,
  author = {Liang, Zhe and Xiao, Fan and Qian, Xiongwen and Zhou, Lei and Jin, Xianfei and Lu, Xuehua and Karichery, Sureshan},
  title = {{A column generation-based heuristic for aircraft recovery problem with airport capacity constraints and maintenance flexibility}},
  journal = {Transportation Research Part B: Methodological},
  year = {2018},
  volume = {113},
  pages = {70--90},
  doi = {10.1016/j.trb.2018.05.007},
  url = {https://doi.org/10.1016/j.trb.2018.05.007}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trb.2018.05.007) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trb.2018.05.007)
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
