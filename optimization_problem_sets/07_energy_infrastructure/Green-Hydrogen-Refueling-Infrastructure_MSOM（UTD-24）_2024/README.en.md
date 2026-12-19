# Hydrogen Service Facilities and Electricity Supply

**English** · [简体中文](README.md#chinese)

**P0034** · Energy and Infrastructure

**Source paper:** From Curtailed Renewable Energy to Green Hydrogen: Infrastructure Planning for Hydrogen Fuel-Cell Vehicles

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0034 mathematical model, page 1 of 2](assets/mathematical_model/page-01.svg)

![P0034 mathematical model, page 2 of 2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

An infrastructure planner jointly designs hydrogen service facilities and their electricity supply. Decisions include facility openings, service and production capacities, and trip routes that depend on those facilities. Coverage, detour limits, and service requirements constrain the transport side, while renewable availability, transmission capacity, and power balance constrain hydrogen production. Hydrogen shipments must connect production with the demand served at each facility. The planner coordinates these linked choices to minimize total spending on service capacity, power equipment, transmission, electricity supply, and hydrogen transport.
<!-- benchmark:scenario-summary:end -->


The 200 refueling stations share a finite renewable source and one connected power grid with 5,001, 5,002 or 5,003 potential production nodes. After reserving a balancing supplier at every station, the cases retain 1,000,000, 1,000,200 and 1,000,400 independently adjustable physical shipments. The original risk cones, service equity and station decisions remain in the planning stage. Gurobi then jointly dispatches supply and renewable power. The checker reconstructs the unique cubic coverage products and verifies every plant’s electricity use, line flows, purchased capacity, grid imports and terminal receipts.

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

He, Long; Ke, Nan; Mao, Ruijiu; Qi, Wei; Zhang, Hongcai. (2024). From Curtailed Renewable Energy to Green Hydrogen: Infrastructure Planning for Hydrogen Fuel-Cell Vehicles. Manufacturing & Service Operations Management, 26(5), 1750–1767. [DOI: 10.1287/msom.2022.0381](https://doi.org/10.1287/msom.2022.0381)

```bibtex
@article{P0034,
  author = {He, Long and Ke, Nan and Mao, Ruijiu and Qi, Wei and Zhang, Hongcai},
  title = {{From Curtailed Renewable Energy to Green Hydrogen: Infrastructure Planning for Hydrogen Fuel-Cell Vehicles}},
  journal = {Manufacturing \& Service Operations Management},
  year = {2024},
  volume = {26},
  number = {5},
  pages = {1750--1767},
  doi = {10.1287/msom.2022.0381},
  url = {https://doi.org/10.1287/msom.2022.0381}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/msom.2022.0381) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/msom.2022.0381)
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
