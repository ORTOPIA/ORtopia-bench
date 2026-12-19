# Surgery Scheduling with Uncertain Durations and Staffing Costs

**English** · [简体中文](README.md#chinese)

**P0087** · Healthcare

**Source paper:** Stochastic Optimization Approaches for an Operating Room and Anesthesiologist Scheduling Problem

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0087 mathematical model, page 1 of 2](assets/mathematical_model/page-01.svg)

![P0087 mathematical model, page 2 of 2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A hospital assigns anesthesiologists and operating rooms to surgeries before their durations are known. It also sets planned start times and shared-resource sequences, opens rooms, and decides whether to call in extra staff. Actual starts may adjust to each duration scenario, creating waiting, idle time, and overtime. Subject to staff eligibility, resource assignments, and sequencing requirements, the hospital balances the cost of deploying resources against the risk of expensive operating outcomes.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Tsang, Man Yiu; Shehadeh, Karmel S.; Curtis, Frank E.; Hochman, Beth R.; Brentjens, Tricia E. (2025). Stochastic Optimization Approaches for an Operating Room and Anesthesiologist Scheduling Problem. Operations Research, 73(3), 1430–1458. [DOI: 10.1287/opre.2022.0258](https://doi.org/10.1287/opre.2022.0258)

```bibtex
@article{P0087,
  author = {Tsang, Man Yiu and Shehadeh, Karmel S. and Curtis, Frank E. and Hochman, Beth R. and Brentjens, Tricia E.},
  title = {{Stochastic Optimization Approaches for an Operating Room and Anesthesiologist Scheduling Problem}},
  journal = {Operations Research},
  year = {2025},
  volume = {73},
  number = {3},
  pages = {1430--1458},
  doi = {10.1287/opre.2022.0258},
  url = {https://doi.org/10.1287/opre.2022.0258}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/opre.2022.0258) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/opre.2022.0258)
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
