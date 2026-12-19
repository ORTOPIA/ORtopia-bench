# Vehicle Deliveries with Consecutive Service Within Customer Clusters

**English** · [简体中文](README.md#chinese)

**P0048** · Warehousing, Logistics and Supply Chains

**Source paper:** Exact Algorithms for the Clustered Vehicle Routing Problem

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0048 mathematical model, page 1 of 1](assets/mathematical_model_en/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A depot uses a fixed fleet of identical vehicles to deliver to customers grouped into clusters. Once a vehicle enters a cluster, it must serve every customer there consecutively before leaving. The dispatcher chooses which clusters each vehicle serves, their visiting order, and the entry and exit customers within each cluster. Travel inside a cluster follows a previously specified shortest path covering all its customers. The aim is to minimize total travel cost within and between clusters while respecting vehicle capacity and the available fleet size.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Battarra, Maria; Erdoğan, Güneş; Vigo, Daniele. (2014). Exact Algorithms for the Clustered Vehicle Routing Problem. Operations Research, 62(1), 58–71. [DOI: 10.1287/opre.2013.1227](https://doi.org/10.1287/opre.2013.1227)

```bibtex
@article{P0048,
  author = {Battarra, Maria and Erdo{\u{g}}an, G{\"{u}}ne{\c{s}} and Vigo, Daniele},
  title = {{Exact Algorithms for the Clustered Vehicle Routing Problem}},
  journal = {Operations Research},
  year = {2014},
  volume = {62},
  number = {1},
  pages = {58--71},
  doi = {10.1287/opre.2013.1227},
  url = {https://doi.org/10.1287/opre.2013.1227}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/opre.2013.1227) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/opre.2013.1227)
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
