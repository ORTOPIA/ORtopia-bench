# Automotive inbound deliveries and reusable containers

**English** · [简体中文](README.md#chinese)

**P0183** · Warehousing, Logistics and Supply Chains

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
| [generator.py](generator.py) | Single-file instance generation, solving and feasibility validation |
| [data_instances](data_instances/README.en.md) | Three small, four medium and three large instances with corresponding results |
| [problem_description/with_symbols](problem_description/with_symbols) | Symbolic descriptions in Chinese and English |
| [problem_description/without_symbols](problem_description/without_symbols) | Plain-language descriptions in Chinese and English |
| [solver_code](solver_code) | Solvers and feasibility checking |

`generator.py` contains the instance construction, solver and feasibility validation code together with the required base data, and runs as a standalone file. Run `python generator.py --help` for scale, seed and output options. Install the third-party libraries used by the problem and configure a license for models using Gurobi.

The three large instances send 333,334, 333,335 and 333,336 suppliers to one automotive warehouse over four days. Each supplier has its own load weight and truck contract and chooses FTL, CES or pooled LTL transportation. The suppliers share the receiving gate, CES quota and LTL volume and weight capacity. The selected mode applies on all four days, and the warehouse capacity comes from the suppliers’ safety stock. Use `--mode-contracts --size` to set the supplier population.


<!-- benchmark:standard-submission:start -->
Standard submission: all ten instances of this problem share [solution_template.json](solution_template.json) in the problem directory. In a copy, enter the SHA-256 of the selected instance file and your own decisions. Remove the top-level `template` marker and save as `my_solution.json`. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->
