# Staged Resource Decisions as Information Is Revealed

**English** · [简体中文](README.md#chinese)

**P0082** · General Optimization and Network Modeling

**Source paper:** Lagrangian Dual Decision Rules for Multistage Stochastic Mixed-Integer Programming

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0082 mathematical model, page 1 of 2](assets/mathematical_model_en/page-01.svg)

![P0082 mathematical model, page 2 of 2](assets/mathematical_model_en/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

An organization makes resource decisions over several stages as uncertain information is gradually revealed. Each decision may use only the history observed so far; identical histories must lead to identical actions regardless of future outcomes. Current resource requirements, the specific restrictions on resource choices, and exact links to the previous stage’s state must all be satisfied. Using the specified joint distribution, which need not assume independent stages, the organization seeks to minimize expected total cost over the complete planning horizon.
<!-- benchmark:scenario-summary:end -->


Each large instance has 17 stages and a binary scenario tree with 131,071 observed histories. Each history at stage t, starting from zero, has t+3 integer resource allocations. The original model has 2,359,295 variables and 2,359,295 constraints. Both child balances use the parent’s total allocation, and one decision is submitted for each observed history. Feasible integer exchanges establish that at least 1,580,868, 1,579,428 and 1,581,458 actual allocations can change in the respective instances. Gurobi solves the full tree and reports a feasible policy, a global lower bound and the relative gap.

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Daryalal, Maryam; Bodur, Merve; Luedtke, James R. (2024). Lagrangian Dual Decision Rules for Multistage Stochastic Mixed-Integer Programming. Operations Research, 72(2), 717–737. [DOI: 10.1287/opre.2022.2366](https://doi.org/10.1287/opre.2022.2366)

```bibtex
@article{P0082,
  author = {Daryalal, Maryam and Bodur, Merve and Luedtke, James R.},
  title = {{Lagrangian Dual Decision Rules for Multistage Stochastic Mixed-Integer Programming}},
  journal = {Operations Research},
  year = {2024},
  volume = {72},
  number = {2},
  pages = {717--737},
  doi = {10.1287/opre.2022.2366},
  url = {https://doi.org/10.1287/opre.2022.2366}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/opre.2022.2366) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/opre.2022.2366)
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
