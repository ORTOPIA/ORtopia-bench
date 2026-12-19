# Electricity Dispatch with Network Fault Responses

**English** · [简体中文](README.md#chinese)

**P0104** · Energy and Infrastructure

**Source paper:** An ADMM-Based Distributed Optimization Method for Solving Security-Constrained AC Optimal Power Flow

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0104 mathematical model, page 1 of 2](assets/mathematical_model/page-01.svg)

![P0104 mathematical model, page 2 of 2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A power operator plans base generation settings and bus voltages together with responses to equipment failures. The plan represents active and reactive power flows, equipment availability, generator limits, and the prescribed output and voltage-control responses after a contingency. Supply–demand deviations and line or transformer overloads may be accommodated through penalized allowances. The operator balances normal generation expense against deviation and overload costs in the base case and across the specified contingency states.
<!-- benchmark:scenario-summary:end -->


One 32-bus grid shares a day-ahead schedule across all single-line outages. The cases have 1,024, 1,025 and 1,026 independently controlled units per bus. Validation covers AC balance, contingency limits and individual reactive dispatch. The direct decision counts for I001, I002 and I003 are at least 1,047,552, 1,048,576 and 1,049,600, respectively.

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Gholami, Amin; Sun, Kaizhao; Zhang, Shixuan; Sun, Xu Andy. (2023). An ADMM-Based Distributed Optimization Method for Solving Security-Constrained Alternating Current Optimal Power Flow. Operations Research, 71(6), 2045–2060. [DOI: 10.1287/opre.2023.2486](https://doi.org/10.1287/opre.2023.2486)

```bibtex
@article{P0104,
  author = {Gholami, Amin and Sun, Kaizhao and Zhang, Shixuan and Sun, Xu Andy},
  title = {{An ADMM-Based Distributed Optimization Method for Solving Security-Constrained Alternating Current Optimal Power Flow}},
  journal = {Operations Research},
  year = {2023},
  volume = {71},
  number = {6},
  pages = {2045--2060},
  doi = {10.1287/opre.2023.2486},
  url = {https://doi.org/10.1287/opre.2023.2486}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/opre.2023.2486) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/opre.2023.2486) · [INFORMS publisher](https://pubsonline.informs.org/doi/10.1287/opre.2023.2486)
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
