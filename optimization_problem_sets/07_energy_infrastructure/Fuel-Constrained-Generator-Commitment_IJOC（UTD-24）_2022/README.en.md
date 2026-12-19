# Fuel-limited electricity generation commitment

**English** · [简体中文](README.md#chinese)

**P0057** · Energy and Infrastructure

**Source paper:** A Polyhedral Study on Fuel-Constrained Unit Commitment

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0057 mathematical model, page 1 of 1](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A generating company must schedule the operation and output of a single unit with a limited total fuel allowance. Its initial condition, minimum running and shutdown periods, output limits, and different ramping capabilities during normal operation and transitions restrict the schedule. Electricity prices and production costs vary across the planning horizon. The company seeks to reduce net operating expense by balancing sales revenue against production, running, startup, and shutdown costs while respecting the fuel and operating requirements.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Pan, Kai; Zhao, Ming; Li, Chung-Lun; Qiu, Feng. (2022). A Polyhedral Study on Fuel-Constrained Unit Commitment. INFORMS Journal on Computing, 34(6), 3309–3324. [DOI: 10.1287/ijoc.2022.1235](https://doi.org/10.1287/ijoc.2022.1235)

```bibtex
@article{P0057,
  author = {Pan, Kai and Zhao, Ming and Li, Chung-Lun and Qiu, Feng},
  title = {{A Polyhedral Study on Fuel-Constrained Unit Commitment}},
  journal = {INFORMS Journal on Computing},
  year = {2022},
  volume = {34},
  number = {6},
  pages = {3309--3324},
  doi = {10.1287/ijoc.2022.1235},
  url = {https://doi.org/10.1287/ijoc.2022.1235}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/ijoc.2022.1235) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/ijoc.2022.1235)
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

## Decisions and verification for large instances

One unit operates over 500,010, 500,011 or 500,012 consecutive periods. The periods share a fuel budget, ramp limits and minimum on/off times. Submit on/off, startup, dispatch and piecewise cost for each period. I001 used the original full Gurobi MIP. The default launcher executes the exact bytes in solver_code/commitment_generator_v1.py. Extract the original program with `python generator.py --extract-original extracted.py` and compare the SHA-256 digests. I002 and I003 add `--priced-ramp` and require Numba. The option prices the shared fuel limit, solves the ramp- and commitment-constrained path for a bound and a feasible warm start, and submits it to the full original Gurobi MIP. Native status, feasible objective and independent bound are recorded separately.
