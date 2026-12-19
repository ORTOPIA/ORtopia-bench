# Generator commitment with demand-responsive dispatch rules

**English** · [简体中文](README.md#chinese)

**P0168** · Energy and Infrastructure

**Source paper:** Multistage Adaptive Robust Optimization for the Unit Commitment Problem

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0168 mathematical model, page 1 of 3](assets/mathematical_model/page-01.svg)

![P0168 mathematical model, page 2 of 3](assets/mathematical_model/page-02.svg)

![P0168 mathematical model, page 3 of 3](assets/mathematical_model/page-03.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A power operator commits generating units before future net demand is known and sets rules for adjusting output to the demand history observed so far. Adjustments may use present and past information, but not future observations. Across the specified demand range, the plan must maintain supply–demand balance and respect generating capacity, ramping, and transmission limits. The operator minimizes commitment and startup expenses together with generation costs under the most costly demand trajectory.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Lorca, Álvaro; Sun, X. Andy; Litvinov, Eugene; Zheng, Tongxin. (2016). Multistage Adaptive Robust Optimization for the Unit Commitment Problem. Operations Research, 64(1), 32–51. [DOI: 10.1287/opre.2015.1456](https://doi.org/10.1287/opre.2015.1456)

```bibtex
@article{P0168,
  author = {Lorca, {\'{A}}lvaro and Sun, X. Andy and Litvinov, Eugene and Zheng, Tongxin},
  title = {{Multistage Adaptive Robust Optimization for the Unit Commitment Problem}},
  journal = {Operations Research},
  year = {2016},
  volume = {64},
  number = {1},
  pages = {32--51},
  doi = {10.1287/opre.2015.1456},
  url = {https://doi.org/10.1287/opre.2015.1456}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/opre.2015.1456) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/opre.2015.1456)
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
