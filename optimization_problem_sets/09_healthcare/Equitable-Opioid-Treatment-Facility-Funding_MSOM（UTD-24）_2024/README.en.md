# Treatment Facility Placement and Periodic Budgets for Opioid Care

**English** · [简体中文](README.md#chinese)

**P0053** · Healthcare

**Source paper:** Equitable Data-Driven Facility Location and Resource Allocation to Fight the Opioid Epidemic

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0053 mathematical model, page 1 of 2](assets/mathematical_model/page-01.svg)

![P0053 mathematical model, page 2 of 2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A public health department chooses how many opioid treatment facilities each county has and allocates a statewide treatment budget over successive periods. Every county retains existing facilities and has at least one; budgets face local bounds, statewide limits, and restrictions on reductions between periods. Exceeding the reference facility total incurs an additional cost. Given ranges for per-facility budget assessment and population transitions connect spending to addiction, recovery, and deaths. The department seeks a better overall outcome by balancing mortality and addiction burdens with county priorities, social vulnerability, population considerations, and facility expansion costs.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Luo, Joyce; Stellato, Bartolomeo. (2024). Frontiers in Operations: Equitable Data-Driven Facility Location and Resource Allocation to Fight the Opioid Epidemic. Manufacturing & Service Operations Management, 26(4), 1229–1244. [DOI: 10.1287/msom.2023.0042](https://doi.org/10.1287/msom.2023.0042)

```bibtex
@article{P0053,
  author = {Luo, Joyce and Stellato, Bartolomeo},
  title = {{Frontiers in Operations: Equitable Data-Driven Facility Location and Resource Allocation to Fight the Opioid Epidemic}},
  journal = {Manufacturing \& Service Operations Management},
  year = {2024},
  volume = {26},
  number = {4},
  pages = {1229--1244},
  doi = {10.1287/msom.2023.0042},
  url = {https://doi.org/10.1287/msom.2023.0042}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/msom.2023.0042) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/msom.2023.0042) · [INFORMS publisher](https://pubsonline.informs.org/doi/10.1287/msom.2023.0042) · [joyceluo.netlify.app](https://joyceluo.netlify.app/publication/thesis/)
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
