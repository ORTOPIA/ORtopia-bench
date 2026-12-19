# Individual Marketing Allocation under Group Policies

**English** · [简体中文](README.md#chinese)

**P0045** · Finance and Business

**Source paper:** Optimizing Scalable Targeted Marketing Policies with Constraints

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0045 mathematical model, page 1 of 1](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A marketing manager allocates activities and their intensity to individuals, allowing fractional or probabilistic assignments rather than only all-or-nothing choices. Individuals may belong to overlapping policy groups. Each group has contact and resource-use requirements, and limits govern differences in average contact intensity and effects between groups. Individuals also have caps on their total intervention intensity. The manager must satisfy these personal and group policies through one consistent allocation while maximizing the expected benefit of the marketing activities.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Lu, Haihao; Simester, Duncan; Zhu, Yuting. (2025). Optimizing Scalable Targeted Marketing Policies with Constraints. Marketing Science, 44(5), 1082–1103. [DOI: 10.1287/mksc.2023.0640](https://doi.org/10.1287/mksc.2023.0640)

```bibtex
@article{P0045,
  author = {Lu, Haihao and Simester, Duncan and Zhu, Yuting},
  title = {{Optimizing Scalable Targeted Marketing Policies with Constraints}},
  journal = {Marketing Science},
  year = {2025},
  volume = {44},
  number = {5},
  pages = {1082--1103},
  doi = {10.1287/mksc.2023.0640},
  url = {https://doi.org/10.1287/mksc.2023.0640}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/mksc.2023.0640) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/mksc.2023.0640)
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
