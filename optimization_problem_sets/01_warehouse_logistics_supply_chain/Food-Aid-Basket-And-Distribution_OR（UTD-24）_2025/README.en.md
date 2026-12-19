# Food Basket Procurement and Delivery with Nutrition and Palatability

**English** · [简体中文](README.md#chinese)

**P0024** · Warehousing, Logistics and Supply Chains

**Source paper:** Mixed-Integer Optimization with Constraint Learning

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0024 mathematical model, page 1 of 3](assets/mathematical_model_en/page-01.svg)

![P0024 mathematical model, page 2 of 3](assets/mathematical_model_en/page-02.svg)

![P0024 mathematical model, page 3 of 3](assets/mathematical_model_en/page-03.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A food-aid organization designs a common daily food basket and plans how to procure and deliver it through a network of suppliers and transfer locations. The basket must meet nutritional requirements, food and category quantity limits, and an established palatability standard. Procurement capacities and transport limits restrict available supply and delivery routes, while every demand location must receive its required allocation for the planning period. The organization seeks the lowest combined procurement and transport cost while providing nutritionally adequate, acceptable food and maintaining balanced flows through transfer points.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Maragno, Donato; Wiberg, Holly; Bertsimas, Dimitris; Birbil, Ş. İlker; den Hertog, Dick; Fajemisin, Adejuyigbe O. (2025). Mixed-Integer Optimization with Constraint Learning. Operations Research, 73(2), 1011–1028. [DOI: 10.1287/opre.2021.0707](https://doi.org/10.1287/opre.2021.0707)

```bibtex
@article{P0024,
  author = {Maragno, Donato and Wiberg, Holly and Bertsimas, Dimitris and Birbil, {\c{S}}. {\.{I}}lker and den Hertog, Dick and Fajemisin, Adejuyigbe O.},
  title = {{Mixed-Integer Optimization with Constraint Learning}},
  journal = {Operations Research},
  year = {2025},
  volume = {73},
  number = {2},
  pages = {1011--1028},
  doi = {10.1287/opre.2021.0707},
  url = {https://doi.org/10.1287/opre.2021.0707}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/opre.2021.0707) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/opre.2021.0707) · [INFORMS publisher](https://pubsonline.informs.org/doi/10.1287/opre.2021.0707) · [www.dare.uva.nl](https://www.dare.uva.nl/id/75bc1905-7fd8-4cb0-862c-cee15a83ec16)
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
