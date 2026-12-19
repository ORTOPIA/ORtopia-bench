# Partitioning a Network into Groups with Short Internal Paths

**English** · [简体中文](README.md#chinese)

**P0198** · General Optimization and Network Modeling

**Source paper:** Partitioning a Graph into Low-Diameter Clusters

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0198 mathematical model, page 1 of 1](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A network organizer partitions every member of a known undirected network into as few groups as possible. Members within each group must remain close enough through connections inside that group: the longest internal shortest-path distance cannot exceed a prescribed limit. The organizer selects from the complete collection of qualifying candidate groups. Every member must belong to exactly one selected group, with neither omissions nor overlapping membership. Connections through outsiders cannot be used to make an otherwise unsuitable group qualify.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language. This paper has been formally published online by the journal (Articles in Advance); volume, issue and page numbers have not yet been assigned.

Zhang, Jack; Silveira, Lucas; Validi, Hamidreza; Smith, Logan; Buchanan, Austin; Hicks, Illya V. (2026). Partitioning a Graph into Low-Diameter Clusters. INFORMS Journal on Computing. Advance online publication (Articles in Advance). [DOI: 10.1287/ijoc.2025.1448](https://doi.org/10.1287/ijoc.2025.1448)

```bibtex
@article{P0198,
  author = {Zhang, Jack and Silveira, Lucas and Validi, Hamidreza and Smith, Logan and Buchanan, Austin and Hicks, Illya V.},
  title = {{Partitioning a Graph into Low-Diameter Clusters}},
  journal = {INFORMS Journal on Computing},
  year = {2026},
  note = {Advance online publication (Articles in Advance)},
  doi = {10.1287/ijoc.2025.1448},
  url = {https://doi.org/10.1287/ijoc.2025.1448}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/ijoc.2025.1448) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/ijoc.2025.1448) · [INFORMS publisher](https://pubsonline.informs.org/doi/10.1287/ijoc.2025.1448)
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
