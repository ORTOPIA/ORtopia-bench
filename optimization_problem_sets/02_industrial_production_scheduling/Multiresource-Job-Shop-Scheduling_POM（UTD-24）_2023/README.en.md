# Flexible Shop Scheduling with Simultaneous Use of Multiple Resources

**English** · [简体中文](README.md#chinese)

**P0075** · Industrial Production and Scheduling

**Source paper:** On the Multiresource Flexible Job-Shop Scheduling Problem with Arbitrary Precedence Graphs

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0075 mathematical model, page 1 of 1](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A manufacturing shop must select equipment and other resources for operations with prescribed precedence relationships and schedule their start times. Each operation requires one candidate from every necessary resource group, and the same physical resource cannot fill two groups. All selected resources work together for the operation’s common duration. The schedule must respect completed predecessors and prevent overlapping use of shared resources, with the aim of finishing all jobs as early as possible.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Kasapidis, Gregory A.; Dauzère‐Pérès, Stéphane; Paraskevopoulos, Dimitris C.; Repoussis, Panagiotis P.; Tarantilis, Christos D. (2023). On the multiresource flexible job‐shop scheduling problem with arbitrary precedence graphs. Production and Operations Management, 32(7), 2322–2330. [DOI: 10.1111/poms.13977](https://doi.org/10.1111/poms.13977)

```bibtex
@article{P0075,
  author = {Kasapidis, Gregory A. and Dauz{\`{e}}re‐P{\'{e}}r{\`{e}}s, St{\'{e}}phane and Paraskevopoulos, Dimitris C. and Repoussis, Panagiotis P. and Tarantilis, Christos D.},
  title = {{On the multiresource flexible job‐shop scheduling problem with arbitrary precedence graphs}},
  journal = {Production and Operations Management},
  year = {2023},
  volume = {32},
  number = {7},
  pages = {2322--2330},
  doi = {10.1111/poms.13977},
  url = {https://doi.org/10.1111/poms.13977}
}
```

Sources: [DOI / publication](https://doi.org/10.1111/poms.13977) · [Crossref DOI metadata](https://api.crossref.org/works/10.1111/poms.13977)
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
