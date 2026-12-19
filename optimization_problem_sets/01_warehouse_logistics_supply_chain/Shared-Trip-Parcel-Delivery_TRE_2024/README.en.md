# Parcel Delivery with Shared Trips and Dedicated Vehicles

**English** · [简体中文](README.md#chinese)

**P0193** · Warehousing, Logistics and Supply Chains

**Source paper:** Tackling the crowdsourced shared-trip delivery problem at scale with a novel decomposition heuristic

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0193 mathematical model, page 1 of 2](assets/mathematical_model_en/page-01.svg)

![P0193 mathematical model, page 2 of 2](assets/mathematical_model_en/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A delivery platform combines private motorists with dedicated delivery vehicles. It chooses complete routes so that each parcel is delivered exactly once. Motorists may decline deliveries or collect parcels at a common depot, make deliveries, and continue to their personal destinations. Routes must respect parcel readiness and delivery deadlines, motorists’ arrival deadlines, vehicle capacities, and dedicated vehicles’ return limits. The platform minimizes detour and per-parcel compensation for motorists together with travel and activation costs for dedicated vehicles.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Large instances and route submissions

A single depot serves 500,000, 500,001 and 500,002 parcels across the three cases. Each stop on the cycle has one parcel and one commuter. All commuters share the orders with one dedicated vehicle. Each depot spoke takes R units and each commuter must reach their personal destination by R+1. They can travel empty or deliver one parcel at the previous, own or next stop. The dedicated car can take any one parcel and return to the depot.

| Case | Gurobi binary route choices | Gurobi constraints | Parcel coverage and shared-driver choice rows |
| --- | ---: | ---: | ---: |
| I001 | 2,500,000 | 1,500,002 | 1,000,000 |
| I002 | 2,500,005 | 1,500,005 | 1,000,002 |
| I003 | 2,500,010 | 1,500,008 | 1,000,004 |

The counts come from the complete route matrix before Gurobi presolve. Every route occurs in a feasible dispatch. All commuters can serve their own stop or deliver one stop clockwise or counterclockwise. The dedicated car can replace any commuter. Each parcel has an own-stop cost A and adjacent service adds a positive detour. At most one dedicated discount can be taken. Summing the own-stop costs and subtracting the largest discount gives a global lower bound, attained by assigning that parcel to the dedicated car. Gurobi reached its objective stop with a native bound of zero. The independent bound certifies optimality.

Submit the complete `ring_route_plan`. The `shared` object supports a default route and overrides indexed by commuter. Codes 0, 1, 2 and 3 mean empty, previous stop, own stop and next stop. Set `dedicated_order` to the parcel served by the dedicated car, or −1 for idle. For example, `{"shared":{"default":2,"overrides":[]},"dedicated_order":-1}` dispatches each commuter to their own stop. The exporter `tools/solution_io.py` also accepts all named binary choices `route[Sdriver,code]` and `route[D0,parcel]`. Supply the objective of the submitted dispatch in `objective_value`.

From this problem directory, run `python generator.py --scale large --size 500000 --customer-cycle --seed 20261122 --time-limit 3600 --out generated/I001` for the first case. Increment the size, seed and output case number by one for each subsequent case.

## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Yang, Dingtong; Hyland, Michael F.; Jayakrishnan, R. (2024). Tackling the crowdsourced shared-trip delivery problem at scale with a novel decomposition heuristic. Transportation Research Part E: Logistics and Transportation Review, 188, Article 103633. [DOI: 10.1016/j.tre.2024.103633](https://doi.org/10.1016/j.tre.2024.103633)

```bibtex
@article{P0193,
  author = {Yang, Dingtong and Hyland, Michael F. and Jayakrishnan, R.},
  title = {{Tackling the crowdsourced shared-trip delivery problem at scale with a novel decomposition heuristic}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2024},
  volume = {188},
  pages = {103633},
  doi = {10.1016/j.tre.2024.103633},
  url = {https://doi.org/10.1016/j.tre.2024.103633}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.tre.2024.103633) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.tre.2024.103633)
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
