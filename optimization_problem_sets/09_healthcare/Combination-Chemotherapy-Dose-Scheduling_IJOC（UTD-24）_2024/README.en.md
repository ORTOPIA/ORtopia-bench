# Discrete Combination Chemotherapy Dosing with Toxicity and Surgery Targets

**English** · [简体中文](README.md#chinese)

**P0437** · Healthcare

**Source paper:** Combination Chemotherapy Optimization with Discrete Dosing

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0437 mathematical model, page 1 of 3](assets/mathematical_model/page-01.svg)

![P0437 mathematical model, page 2 of 3](assets/mathematical_model/page-02.svg)

![P0437 mathematical model, page 3 of 3](assets/mathematical_model/page-03.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

The three large cases use one patient’s three-day administration grid and contain 19,231, 19,232 and 19,233 response categories. Gurobi builds 1,000,456, 1,000,508 and 1,000,560 variables with 1,077,632, 1,077,688 and 1,077,744 constraints, respectively. All categories and scenarios share a treatment schedule. Each of two oral medications has nine permitted meal times. The third has 13 grid points, including the terminal point, after which there is no modeled state transition. These prescribed courses therefore have at most 31 administration coordinates and three daily rest switches. Thirty of the administration coordinates precede a modeled transition. This bound applies to the specified course and administration windows.

An oncology research team schedules doses and timing for preoperative combination chemotherapy over a fixed treatment horizon. It considers drug concentrations and cell dynamics under different tumor-composition scenarios. Plans must follow per-dose and daily limits, meal-time oral dosing, tablet quantities, and rest-day rules, while using the specified toxicity approximation and conservative surgical-readiness assessment. A common treatment schedule applies across scenarios. The objective focuses on improving tumor suppression at the end of treatment in the most likely tumor scenario.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Ajayi, Temitayo; Hosseinian, Seyedmohammadhossein; Schaefer, Andrew J.; Fuller, Clifton D. (2024). Combination Chemotherapy Optimization with Discrete Dosing. INFORMS Journal on Computing, 36(2), 434–455. [DOI: 10.1287/ijoc.2022.0207](https://doi.org/10.1287/ijoc.2022.0207)

```bibtex
@article{P0437,
  author = {Ajayi, Temitayo and Hosseinian, Seyedmohammadhossein and Schaefer, Andrew J. and Fuller, Clifton D.},
  title = {{Combination Chemotherapy Optimization with Discrete Dosing}},
  journal = {INFORMS Journal on Computing},
  year = {2024},
  volume = {36},
  number = {2},
  pages = {434--455},
  doi = {10.1287/ijoc.2022.0207},
  url = {https://doi.org/10.1287/ijoc.2022.0207}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/ijoc.2022.0207) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/ijoc.2022.0207) · [INFORMS publisher](https://pubsonline.informs.org/doi/10.1287/ijoc.2022.0207) · [pubmed.ncbi.nlm.nih.gov](https://pubmed.ncbi.nlm.nih.gov/38883557/)
<!-- benchmark:paper-citation:end -->


| File or directory | Contents |
| --- | --- |
| [paper.pdf](paper.pdf) | Source paper |
| [mathematical_model.tex](mathematical_model.tex) | Mathematical model |
| [generator.py](generator.py) | Standalone construction, solving and validation |
| [data_instances/README.en.md](data_instances/README.en.md) | 3 small, 4 medium and 3 large instances with results |
| [problem_description/with_symbols](problem_description/with_symbols) | Symbolic descriptions in Chinese and English |
| [problem_description/without_symbols](problem_description/without_symbols) | Plain-language descriptions in Chinese and English |
| [solver_code](solver_code) | Solver, checker and source manifest |

The selected discrete-dose model, printed white-cell approximation and three-drug operational rules are retained. Instances are synthetic experimental inputs.

Construction freezes base data, constructs a complete feasible witness, calibrates controlled bounds, and checks every original equation and constraint effectiveness. Public `instance.json` files exclude construction witnesses and answers; results are stored separately in `solution.json`.

All 10 native incumbents passed independent feasibility checks and were then stopped with status `INTERRUPTED`. This certifies feasibility, not optimality.

Run `python generator.py --help` for generation, solve and check options. Generation does not optimize by default; explicit solves require `gurobipy` and a valid license.

```shell
python generator.py --output-dir generated --scale all --seed 20261113
python generator.py --check --instance data_instances/small/I001/instance.json --solution data_instances/small/I001/solution.json
```


<!-- benchmark:standard-submission:start -->
Standard submission: all ten instances of this problem share [solution_template.json](solution_template.json) in the problem directory. In a copy, enter the SHA-256 of the selected instance file and your own decisions. Remove the top-level `template` marker and save as `my_solution.json`. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->

The large instances retain 12 time steps and four scenarios. A single shared synthetic schedule governs 19,231 to 19,233 response categories. Use `--categories` to choose the count. Generation freezes the random primitives, propagates a complete nonzero witness, calibrates the original bounds and checks the witness together with both selective counterexamples. The solver substitutes the linear state recurrence to obtain a lower bound, then supplies the candidate to the complete native Gurobi model with all category, time and scenario states. The public checker replays every original constraint and the objective.
