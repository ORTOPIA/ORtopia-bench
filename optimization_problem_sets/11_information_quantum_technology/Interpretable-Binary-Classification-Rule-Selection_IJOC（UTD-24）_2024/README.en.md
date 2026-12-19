# Learning Short Classification Rules from Observed Features

**English** · [简体中文](README.md#chinese)

**P0099** · Information and Quantum Technology

**Source paper:** Iterative Rule Extension for Logic Analysis of Data: An MILP-Based Heuristic to Derive Interpretable Binary Classifiers from Large Data Sets

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0099 mathematical model, page 1 of 1](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

An analyst seeks short, interpretable feature rules from observations with positive and negative labels. Each rule selects conditions indicating whether particular features are present, subject to a fixed number of rules and a limit on features per rule. Acceptance and classification records for the two classes follow the specified requirements, and observation weights express their importance. Empty rules remain permitted. The objective is to maximize the total weight of correctly recorded classifications while keeping the selected rules compact.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Balvert, Marleen. (2024). Iterative Rule Extension for Logic Analysis of Data: An MILP-Based Heuristic to Derive Interpretable Binary Classifiers from Large Data Sets. INFORMS Journal on Computing, 36(3), 723–741. [DOI: 10.1287/ijoc.2021.0284](https://doi.org/10.1287/ijoc.2021.0284)

```bibtex
@article{P0099,
  author = {Balvert, Marleen},
  title = {{Iterative Rule Extension for Logic Analysis of Data: An MILP-Based Heuristic to Derive Interpretable Binary Classifiers from Large Data Sets}},
  journal = {INFORMS Journal on Computing},
  year = {2024},
  volume = {36},
  number = {3},
  pages = {723--741},
  doi = {10.1287/ijoc.2021.0284},
  url = {https://doi.org/10.1287/ijoc.2021.0284}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/ijoc.2021.0284) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/ijoc.2021.0284)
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

Each large instance uses 96 distinct training observations with 1,000,003, 1,000,004 or 1,000,005 binary features. Every feature has a distinct measured signature across the training set. The classifier combines two conjunctions, each using at most two features, and maximizes weighted correct classifications. Use `--size` for the observation count and `--features` for the predictor count.


<!-- benchmark:standard-submission:start -->
Standard submission: all ten instances of this problem share [solution_template.json](solution_template.json) in the problem directory. In a copy, enter the SHA-256 of the selected instance file and your own decisions. Remove the top-level `template` marker and save as `my_solution.json`. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->
