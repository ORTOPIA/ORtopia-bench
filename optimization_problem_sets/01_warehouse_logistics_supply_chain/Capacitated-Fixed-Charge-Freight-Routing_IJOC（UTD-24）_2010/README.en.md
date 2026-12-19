# Indivisible Freight Routing with Fixed Link Activation Costs

**English** · [简体中文](README.md#chinese)

**P0007** · Warehousing, Logistics and Supply Chains

**Source paper:** Combining Exact and Heuristic Approaches for the Capacitated Fixed Charge Network Flow Problem

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0007 mathematical model, page 1 of 1](assets/mathematical_model_en/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A transport operator must route several commodities through a directed network while choosing which links to activate. Each commodity has a fixed origin, destination, and demand, and its entire shipment must follow one path. Different commodities may share a link, but their combined loads cannot exceed its capacity. Activating a link incurs a fixed charge, while moving freight also incurs volume-based transport costs. The operator jointly selects shipment paths and active links to meet every demand at the lowest combined cost, without splitting shipments or reducing required quantities.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Hewitt, Mike; Nemhauser, George L.; Savelsbergh, Martin W. P. (2010). Combining Exact and Heuristic Approaches for the Capacitated Fixed-Charge Network Flow Problem. INFORMS Journal on Computing, 22(2), 314–325. [DOI: 10.1287/ijoc.1090.0348](https://doi.org/10.1287/ijoc.1090.0348)

```bibtex
@article{P0007,
  author = {Hewitt, Mike and Nemhauser, George L. and Savelsbergh, Martin W. P.},
  title = {{Combining Exact and Heuristic Approaches for the Capacitated Fixed-Charge Network Flow Problem}},
  journal = {INFORMS Journal on Computing},
  year = {2010},
  volume = {22},
  number = {2},
  pages = {314--325},
  doi = {10.1287/ijoc.1090.0348},
  url = {https://doi.org/10.1287/ijoc.1090.0348}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/ijoc.1090.0348) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/ijoc.1090.0348)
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
