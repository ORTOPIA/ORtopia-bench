# Passenger service with synchronized transfers

**English** · [简体中文](README.md#chinese)

**P0112** · Public Transit and Shared Mobility

**Source paper:** The pickup and delivery problem with synchronized en-route transfers for microtransit planning

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0112 mathematical model, page 1 of 3](assets/mathematical_model_en/page-01.svg)

![P0112 mathematical model, page 2 of 3](assets/mathematical_model_en/page-02.svg)

![P0112 mathematical model, page 3 of 3](assets/mathematical_model_en/page-03.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A microtransit operator routes vehicles and passengers while allowing transfers between vehicles along the journey. Decisions include vehicle routes, passenger carriage, pickup times, and waiting at transfer points. Capacity must hold on every road segment, every request must reach its designated destination, and transferring vehicles must be present at the same node during overlapping intervals. The operator minimizes a weighted combination of vehicle travel, passenger pickup time, demand-weighted carriage costs, and vehicle dwelling time.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Fu, Zhexi; Chow, Joseph Y.J. (2022). The pickup and delivery problem with synchronized en-route transfers for microtransit planning. Transportation Research Part E: Logistics and Transportation Review, 157, Article 102562. [DOI: 10.1016/j.tre.2021.102562](https://doi.org/10.1016/j.tre.2021.102562)

```bibtex
@article{P0112,
  author = {Fu, Zhexi and Chow, Joseph Y.J.},
  title = {{The pickup and delivery problem with synchronized en-route transfers for microtransit planning}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2022},
  volume = {157},
  pages = {102562},
  doi = {10.1016/j.tre.2021.102562},
  url = {https://doi.org/10.1016/j.tre.2021.102562}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.tre.2021.102562) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.tre.2021.102562)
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

Each large case uses 250, 251 or 252 nine-seat vehicles on one four-stop line. Riders choose a vehicle for each ridden leg and can transfer at the synchronized intermediate stop. The generator solves with spare capacity, calibrates each bus to its measured peak load, and solves again. Use `--level large --fleet-size 250` for the first case size. A `fleet_policy` includes routes, vehicle clocks and dwell, and each rider’s legs and times. The verifier reconstructs the original vehicle flows, capacity, transfer and timing constraints.
