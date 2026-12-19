# Drone Delivery Network Operations in a Circular Market

**English** · [简体中文](README.md#chinese)

**P0039** · Unmanned Aerial Vehicles

Warehousing, Logistics and Supply Chains. Determine delivery-center sizes and their service areas.

**Source paper:** Retail Deliveries by Drones: How Will Logistics Networks Change?

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0039 mathematical model, page 1 of 1](assets/mathematical_model_en/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A retailer operates drone delivery in a circular market with customers uniformly distributed around its edge. It chooses the scale of its delivery-center network, drone speed, and each center's service range. Delivery-time promises divide the service area into zones and affect customer demand, while coverage and speed also influence delivery expense. Total coverage cannot exceed the market. The retailer balances merchandise revenue against distance- and speed-related delivery costs and network operating costs to seek a more profitable service configuration.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Perera, Sandun; Dawande, Milind; Janakiraman, Ganesh; Mookerjee, Vijay. (2020). Retail Deliveries by Drones: How Will Logistics Networks Change? Production and Operations Management, 29(9), 2019–2034. [DOI: 10.1111/poms.13217](https://doi.org/10.1111/poms.13217)

```bibtex
@article{P0039,
  author = {Perera, Sandun and Dawande, Milind and Janakiraman, Ganesh and Mookerjee, Vijay},
  title = {{Retail Deliveries by Drones: How Will Logistics Networks Change?}},
  journal = {Production and Operations Management},
  year = {2020},
  volume = {29},
  number = {9},
  pages = {2019--2034},
  doi = {10.1111/poms.13217},
  url = {https://doi.org/10.1111/poms.13217}
}
```

Sources: [DOI / publication](https://doi.org/10.1111/poms.13217) · [Crossref DOI metadata](https://api.crossref.org/works/10.1111/poms.13217)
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

## Million-variable large instances

The network shares three policy choices for centre scale n, flight speed ω and service arc β. Each zone i has the original promised delivery time τᵢ=iβ/(Mω). The large cases contain 1,000,000, 1,010,000 and 1,020,000 zones. The solver retains the promise for each zone and the checker verifies every one. In the supplied `solution_template.json`, set `n`, `omega` and `beta` under `decisions.solution` and enter the profit for that policy in `decisions.objective_value`. The checker reconstructs each zone’s promised time from the original equations and verifies coverage and profit. The zero-service policy below is feasible on all three large instances. It replaces the template’s `decisions` object.

```json
{"solution":{"n":0,"omega":0,"beta":0},"objective_value":0}
```

You can also submit the explicit vector `zone_time_primal` and numeric `objective`. Store `n`, `omega`, `beta` and every promised time in zone order as little-endian float64 values, compress with zlib and encode with Base64.

```bash
python generator.py --scale large --zone-times --size 1000000 --seed 20260391 --time-limit 3600 --out generated/I001
```
