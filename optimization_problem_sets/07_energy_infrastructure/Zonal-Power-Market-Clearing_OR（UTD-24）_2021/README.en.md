# Day-ahead zonal power-market clearing

**English** · [简体中文](README.md#chinese)

**P0209** · Energy and Infrastructure

Finance and Business. Determine accepted market-offer quantities jointly with zonal clearing prices.

**Source paper:** Transmission Capacity Allocation in Zonal Electricity Markets

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0209 mathematical model, page 1 of 2](assets/mathematical_model/page-01.svg)

![P0209 mathematical model, page 2 of 2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A day-ahead electricity market decides which slow-generator blocks to accept, how much generation and reserve to procure, and how consumers and reserve demand respond. Exchanges between trading zones must balance and satisfy the complete supplied network-security boundary. Minimum generator output, total capacity, and reserve-area requirements constrain the decisions, while prices and surplus records must support the clearing outcome. The objective minimizes the specified generation, block, and demand-response costs while meeting the day-ahead supply, reserve, and network-security requirements.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Aravena, Ignacio; Lété, Quentin; Papavasiliou, Anthony; Smeers, Yves. (2021). Transmission Capacity Allocation in Zonal Electricity Markets. Operations Research, 69(4), 1240–1255. [DOI: 10.1287/opre.2020.2082](https://doi.org/10.1287/opre.2020.2082)

```bibtex
@article{P0209,
  author = {Aravena, Ignacio and L{\'{e}}t{\'{e}}, Quentin and Papavasiliou, Anthony and Smeers, Yves},
  title = {{Transmission Capacity Allocation in Zonal Electricity Markets}},
  journal = {Operations Research},
  year = {2021},
  volume = {69},
  number = {4},
  pages = {1240--1255},
  doi = {10.1287/opre.2020.2082},
  url = {https://doi.org/10.1287/opre.2020.2082}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/opre.2020.2082) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/opre.2020.2082)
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

## Decisions and verification for large instances

Two zones trade over one limited interconnector and clear energy and reserves in a shared market. Each generator offers dispatchable energy and reserve headroom. Exchanging awards within a zone preserves the original power balances, reserve requirements and supporting prices. The `energy_offer_factor` and `area_reserve_requirement` inputs in `paired_market` reproduce the bids and area requirements.
