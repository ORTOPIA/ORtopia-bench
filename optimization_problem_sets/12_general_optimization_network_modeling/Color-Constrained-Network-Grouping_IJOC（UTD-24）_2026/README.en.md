# Selecting a Colorful Connected Group and Its Boundary

**English** · [简体中文](README.md#chinese)

**P0435** · General Optimization and Network Modeling

**Source paper:** Branch-and-Cut Algorithms for Colorful Components Problems

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0435 mathematical model, page 1 of 1](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A network analyst selects a connected group in an undirected network whose colors represent categories, and identifies its neighboring external boundary members. No color may occur more than once inside the selected group, while every color present on its boundary must be represented inside. Both the group and the remaining network must be connected, and additional checks compare internal connectivity with boundary connections. The objective maximizes the number of links between the selected group and its boundary while respecting these structural conditions.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Archetti, Claudia; Cerulli, Martina; Sorgente, Carmine. (2026). Branch-and-Cut Algorithms for Colorful Components Problems. INFORMS Journal on Computing, 38(3), 693–709. [DOI: 10.1287/ijoc.2024.0927](https://doi.org/10.1287/ijoc.2024.0927)

```bibtex
@article{P0435,
  author = {Archetti, Claudia and Cerulli, Martina and Sorgente, Carmine},
  title = {{Branch-and-Cut Algorithms for Colorful Components Problems}},
  journal = {INFORMS Journal on Computing},
  year = {2026},
  volume = {38},
  number = {3},
  pages = {693--709},
  doi = {10.1287/ijoc.2024.0927},
  url = {https://doi.org/10.1287/ijoc.2024.0927}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/ijoc.2024.0927) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/ijoc.2024.0927)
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


The large tier extends the original clique-and-peripheral-vertex construction. The core order and peripheral neighbors encode every graph edge and determine induced edge connectivity. Signed spanning-tree flow enforces the original acyclicity and cardinality, and an independent replay checks graph membership, colors, induced connectivity and every selected edge.
