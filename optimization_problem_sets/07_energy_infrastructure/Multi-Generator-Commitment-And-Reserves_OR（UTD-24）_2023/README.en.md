# Generator Operation with Demand and Reserve Coverage

**English** · [简体中文](README.md#chinese)

**P0069** · Energy and Infrastructure

**Source paper:** On the Structure of Decision Diagram-Representable Mixed-Integer Programs with Application to Unit Commitment

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0069 mathematical model, page 1 of 1](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A power operator schedules the on and off periods, actual output, and available capacity of several generating units to cover electricity load and reserve requirements over time. The schedule must connect to the given initial conditions and respect output limits, ramping capabilities, and prescribed running and shutdown requirements. Startup expenses also depend on the preceding time out of operation. Coordinating the units allows the operator to reduce total fixed running, generation, and startup costs across the planning horizon.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Salemi, Hosseinali; Davarnia, Danial. (2023). On the Structure of Decision Diagram–Representable Mixed-Integer Programs with Application to Unit Commitment. Operations Research, 71(6), 1943–1959. [DOI: 10.1287/opre.2022.2353](https://doi.org/10.1287/opre.2022.2353)

```bibtex
@article{P0069,
  author = {Salemi, Hosseinali and Davarnia, Danial},
  title = {{On the Structure of Decision Diagram--Representable Mixed-Integer Programs with Application to Unit Commitment}},
  journal = {Operations Research},
  year = {2023},
  volume = {71},
  number = {6},
  pages = {1943--1959},
  doi = {10.1287/opre.2022.2353},
  url = {https://doi.org/10.1287/opre.2022.2353}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/opre.2022.2353) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/opre.2022.2353)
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

The three large instances schedule 125,001, 125,002 and 125,003 generators over four consecutive periods. Each unit has its own bid and capacity. Unit commitment and dispatch satisfy shared energy and reserve requirements and inter-period ramp limits. Use `--units` to set the fleet size.


<!-- benchmark:standard-submission:start -->
Standard submission: all ten instances of this problem share [solution_template.json](solution_template.json) in the problem directory. In a copy, enter the SHA-256 of the selected instance file and your own decisions. Remove the top-level `template` marker and save as `my_solution.json`. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->
