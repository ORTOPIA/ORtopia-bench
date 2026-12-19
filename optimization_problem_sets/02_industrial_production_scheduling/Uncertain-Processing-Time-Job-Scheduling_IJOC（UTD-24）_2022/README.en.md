# Machine Assignment and Scheduling with Uncertain Processing Times

**English** · [简体中文](README.md#chinese)

**P0079** · Industrial Production and Scheduling

**Source paper:** Stochastic Planning and Scheduling with Logic-Based Benders Decomposition

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0079 mathematical model, page 1 of 2](assets/mathematical_model_en/page-01.svg)

![P0079 mathematical model, page 2 of 2](assets/mathematical_model_en/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A production planner assigns each job to a machine before its processing-time scenario is known, then chooses scenario-specific start times. Machine assignments remain unchanged across scenarios, and each job must start after release and continue without interruption. A machine’s limit applies to simultaneous resource consumption, so multiple jobs may run together when capacity permits. The planner seeks to minimize the scenario-weighted time required to finish all jobs while satisfying these assignment, timing, and capacity requirements.
<!-- benchmark:scenario-summary:end -->


The three large instances have 10,001, 10,002 and 10,003 distinct positive-probability processing-time scenarios. Jobs receive a shared machine assignment before uncertainty is revealed, then receive an actual start time in each scenario. After capacity and scheduling the other jobs are checked, I001, I002 and I003 have at least 2,400,240, 1,120,224 and 1,120,336 selectable starts.

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Elçi, Özgün; Hooker, John. (2022). Stochastic Planning and Scheduling with Logic-Based Benders Decomposition. INFORMS Journal on Computing, 34(5), 2428–2442. [DOI: 10.1287/ijoc.2022.1184](https://doi.org/10.1287/ijoc.2022.1184)

```bibtex
@article{P0079,
  author = {El{\c{c}}i, {\"{O}}zg{\"{u}}n and Hooker, John},
  title = {{Stochastic Planning and Scheduling with Logic-Based Benders Decomposition}},
  journal = {INFORMS Journal on Computing},
  year = {2022},
  volume = {34},
  number = {5},
  pages = {2428--2442},
  doi = {10.1287/ijoc.2022.1184},
  url = {https://doi.org/10.1287/ijoc.2022.1184}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/ijoc.2022.1184) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/ijoc.2022.1184)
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
