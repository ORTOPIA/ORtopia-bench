# Inventory Purchasing with Demand-Distribution Ambiguity

**English** · [简体中文](README.md#chinese)

**P0036** · Warehousing, Logistics and Supply Chains

**Source paper:** The Terminator: An Integration of Inner and Outer Approximations for Solving Wasserstein Distributionally Robust Chance Constrained Programs via Variable Fixing

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0036 mathematical model, page 1 of 1](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

An inventory planner uses observed demand samples to choose a purchase plan while protecting against changes in the underlying demand distribution. Resource ceilings restrict purchasing activity, demand components may be related, and the permitted risk and distributional variation are specified in advance. The plan must retain enough demand samples for service checks and provide the required margins against uncertainty. Among purchasing arrangements that satisfy these resource and risk requirements, the planner seeks the lowest common cost ceiling.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Jiang, Nan; Xie, Weijun. (2025). The Terminator: An Integration of Inner and Outer Approximations for Solving Wasserstein Distributionally Robust Chance Constrained Programs via Variable Fixing. INFORMS Journal on Computing, 37(2), 381–412. [DOI: 10.1287/ijoc.2023.0299](https://doi.org/10.1287/ijoc.2023.0299)

```bibtex
@article{P0036,
  author = {Jiang, Nan and Xie, Weijun},
  title = {{The Terminator: An Integration of Inner and Outer Approximations for Solving Wasserstein Distributionally Robust Chance Constrained Programs via Variable Fixing}},
  journal = {INFORMS Journal on Computing},
  year = {2025},
  volume = {37},
  number = {2},
  pages = {381--412},
  doi = {10.1287/ijoc.2023.0299},
  url = {https://doi.org/10.1287/ijoc.2023.0299}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/ijoc.2023.0299) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/ijoc.2023.0299)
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
