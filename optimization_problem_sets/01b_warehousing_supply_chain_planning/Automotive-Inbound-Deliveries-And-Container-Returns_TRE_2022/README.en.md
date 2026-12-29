# Automotive inbound deliveries and reusable containers

**English** · [简体中文](README.zh-CN.md)

**P0183** · Warehousing and Supply Chain Planning

**Source paper:** Optimizing automotive inbound logistics: A mixed-integer linear programming approach

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0183 mathematical model, page 1 of 2](assets/mathematical_model/page-01.svg)

![P0183 mathematical model, page 2 of 2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

An automotive plant coordinates inbound supplier deliveries and reusable-container use, selecting each supplier’s transport mode, delivery dates, frequency, and quantities, together with empty-container returns. The plan maintains required inventory and safety reserves while respecting receiving-gate capacity, storage resources, and vehicle weight and volume limits. Some delivery patterns must repeat between the two halves of the planning cycle. The plant minimizes transportation, empty-return, ordering, and container rental and investment costs.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Baller, Reinhard; Fontaine, Pirmin; Minner, Stefan; Lai, Zhen. (2022). Optimizing automotive inbound logistics: A mixed-integer linear programming approach. Transportation Research Part E: Logistics and Transportation Review, 163, Article 102734. [DOI: 10.1016/j.tre.2022.102734](https://doi.org/10.1016/j.tre.2022.102734)

```bibtex
@article{P0183,
  author = {Baller, Reinhard and Fontaine, Pirmin and Minner, Stefan and Lai, Zhen},
  title = {{Optimizing automotive inbound logistics: A mixed-integer linear programming approach}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2022},
  volume = {163},
  pages = {102734},
  doi = {10.1016/j.tre.2022.102734},
  url = {https://doi.org/10.1016/j.tre.2022.102734}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.tre.2022.102734) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.tre.2022.102734)
<!-- benchmark:paper-citation:end -->

| File or directory | Contents |
| --- | --- |
| [paper.pdf](paper.pdf) | Source paper |
| [mathematical_model.tex](mathematical_model.tex) | Mathematical model |
| [generator.py](generator.py) | Instance generator |
| [data_instances](data_instances/) | Input data by tier and case ID |
| [problem_description/with_symbols](problem_description/with_symbols) | Symbolic descriptions in Chinese and English |
| [problem_description/without_symbols](problem_description/without_symbols) | Plain-language descriptions in Chinese and English |
| [solver_code](solver_code) | Solvers and feasibility checking |

From this problem directory in the repository, run `python generator.py --help` to see the generation options. Published inputs are under `data_instances/` by tier and case ID. Use `solver_code/check_feasibility.py` to check a solution.

In large instance H001, 5,123 suppliers deliver over 24 days, sharing 42 transportation zones and 12 storage resources. Choose FTL, CES or LTL for each supplier and record deliveries, empty returns, inventory and tariff bands.


<!-- benchmark:standard-submission:start -->
Use the case-specific template under `solutions/<tier>/<case>/` when available. Otherwise, use [solution_template.json](solution_template.json) in the problem directory. Fill in the decisions. If the template includes `instance_sha256`, use the SHA-256 of the selected instance file. Remove the top-level `template` marker before submission.
<!-- benchmark:standard-submission:end -->
