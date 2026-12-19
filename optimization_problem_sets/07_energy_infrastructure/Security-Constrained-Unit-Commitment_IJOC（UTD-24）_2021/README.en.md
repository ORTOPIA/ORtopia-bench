# Daily Security-Constrained Unit Commitment for a Grid Control Center

**English** · [简体中文](README.md#chinese)

**P0078** · Energy and Infrastructure

**Source paper:** Learning to Solve Large-Scale Security-Constrained Unit Commitment Problems

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0078 mathematical model, page 1 of 2](assets/mathematical_model_en/page-01.svg)

![P0078 mathematical model, page 2 of 2](assets/mathematical_model_en/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A grid dispatcher plans hourly commitment, generation, and reserves for one independent operating day. Demand and reserve requirements must be met while respecting generating capacity, ramping limits, and minimum operating and shutdown durations. The same generation schedule must also satisfy transmission limits in normal operation and under every specified line contingency. The objective is to minimize startup, operating, and generation costs. Each operating day receives an independent initial state and operating plan.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Xavier, Álinson S.; Qiu, Feng; Ahmed, Shabbir. (2021). Learning to Solve Large-Scale Security-Constrained Unit Commitment Problems. INFORMS Journal on Computing, 33(2), 739–756. [DOI: 10.1287/ijoc.2020.0976](https://doi.org/10.1287/ijoc.2020.0976)

```bibtex
@article{P0078,
  author = {Xavier, {\'{A}}linson S. and Qiu, Feng and Ahmed, Shabbir},
  title = {{Learning to Solve Large-Scale Security-Constrained Unit Commitment Problems}},
  journal = {INFORMS Journal on Computing},
  year = {2021},
  volume = {33},
  number = {2},
  pages = {739--756},
  doi = {10.1287/ijoc.2020.0976},
  url = {https://doi.org/10.1287/ijoc.2020.0976}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/ijoc.2020.0976) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/ijoc.2020.0976) · [INFORMS publisher](https://pubsonline.informs.org/doi/10.1287/ijoc.2020.0976)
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

Each of `large/I001` through `large/I003` schedules one 24-hour operating day. The model keeps 45 conventional generators and distributes the remaining original generator’s full nameplate capacity among 14,001, 14,002 or 14,003 physical generating devices at the same bus. Each device has its own identifier, rating, commitment, dispatch and reserve. All devices share hourly demand, reserve obligations and contingency transmission limits. Use `--devices` to set the fleet size and `--source-day` to select the source operating day.
