# Cloud Capacity Expansion and Cluster Placement under Uncertain Demand

**English** · [简体中文](README.md#chinese)

**P0058** · Information and Quantum Technology

**Source paper:** Efficient Cloud Server Deployment Under Demand Uncertainty

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0058 mathematical model, page 1 of 2](assets/mathematical_model/page-01.svg)

![P0058 mathematical model, page 2 of 2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A cloud provider plans rack expansion and chooses suppliers, data centers, and installation dates for existing cluster requests and uncertain future requests. Expansion and decisions for known requests are made in advance, while new requests can be accommodated after demand becomes clear. Rack space, supplier inventories, compatibility, and daily installation capacity limit the choices. The provider balances construction, transportation, installation timing, and unserved-request costs, with particular attention to demand scenarios that could become especially expensive.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Liu, Rui Peng; Mellou, Konstantina; Gong, Evelyn Xiao-Yue; Li, Beibin; Coffee, Thomas; Pathuri, Jeevan; Simchi-Levi, David; Menache, Ishai. (2025). Efficient Cloud Server Deployment Under Demand Uncertainty. Manufacturing & Service Operations Management, 27(2), 425–440. [DOI: 10.1287/msom.2023.0372](https://doi.org/10.1287/msom.2023.0372)

```bibtex
@article{P0058,
  author = {Liu, Rui Peng and Mellou, Konstantina and Gong, Evelyn Xiao-Yue and Li, Beibin and Coffee, Thomas and Pathuri, Jeevan and Simchi-Levi, David and Menache, Ishai},
  title = {{Efficient Cloud Server Deployment Under Demand Uncertainty}},
  journal = {Manufacturing \& Service Operations Management},
  year = {2025},
  volume = {27},
  number = {2},
  pages = {425--440},
  doi = {10.1287/msom.2023.0372},
  url = {https://doi.org/10.1287/msom.2023.0372}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/msom.2023.0372) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/msom.2023.0372)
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
