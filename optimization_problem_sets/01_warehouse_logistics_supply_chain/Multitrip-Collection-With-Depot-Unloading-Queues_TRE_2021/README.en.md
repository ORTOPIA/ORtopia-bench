# Collection Routes with Time Windows and Queued Depot Unloading

**English** · [简体中文](README.md#chinese)

**P0094** · Warehousing, Logistics and Supply Chains

**Source paper:** The multi-trip vehicle routing problem with time windows and unloading queue at depot

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0094 mathematical model, page 1 of 1](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A collection fleet visits customers within service time windows and may make several depot-return trips during the day. Planning includes each trip’s sequence and departure time as well as a continuous unloading reservation. A vehicle remains occupied throughout travel, service, waiting, and unloading. Load capacity, available vehicles, and simultaneous unloading positions are limited, and every customer must be served exactly once. The operator seeks the shortest total driving distance across the full day’s collection work.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Large collection and unloading schedules

One depot serves collection stops on a single road cycle. Three of every sixteen stops are early customers with a one-unit pickup. Each of the other thirteen fills a vehicle in a later time window. Early customers can be visited individually or as ordered adjacent pairs. Vehicles remain occupied until unloading finishes and can then begin another trip. Delaying an early unloading reservation competes with the late peak for vehicles and unloading positions.

| Case | Customer coverage equalities | Selectable early trip and unloading choices | Gurobi binary columns | Gurobi rows |
| --- | ---: | ---: | ---: | ---: |
| I001 | 1,000,000 | 1,312,500 | 2,125,000 | 1,000,009 |
| I002 | 1,000,016 | 1,312,521 | 2,125,034 | 1,000,025 |
| I003 | 1,000,032 | 1,312,542 | 2,125,068 | 1,000,041 |

Each customer equality is necessary. Removing its singleton from a complete singleton schedule misses precisely that pickup. Gurobi loads the complete nondominated trip domain of (44)–(48), including compulsory late trips, five fleet-event rows and four unloading-slot rows. At most one of the two adjacent pairs in each early triple can be used. Subtracting the larger pair saving for every triple from the full singleton distance gives a global distance lower bound. A verified joint fleet schedule attains it.

Submit the least-significant-bit-first packed `collection_vector` and its original route distance `objective`. The input's `columns` field gives the column order by unloading slot, sequence and group, followed by the late trips in customer order. The exporter `tools/solution_io.py` can also accept all original named binary values `theta[0]` through `theta[column count−1]`. From this problem directory, run `python generator.py --scale large --collection-wheel --size 1000000 --seed 20260995 --time-limit 3600 --out generated/I001` for the first case. For each subsequent case add 16 customers and increment the seed by one.

## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Huang, Nan; Li, Jiliu; Zhu, Wenbin; Qin, Hu. (2021). The multi-trip vehicle routing problem with time windows and unloading queue at depot. Transportation Research Part E: Logistics and Transportation Review, 152, Article 102370. [DOI: 10.1016/j.tre.2021.102370](https://doi.org/10.1016/j.tre.2021.102370)

```bibtex
@article{P0094,
  author = {Huang, Nan and Li, Jiliu and Zhu, Wenbin and Qin, Hu},
  title = {{The multi-trip vehicle routing problem with time windows and unloading queue at depot}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2021},
  volume = {152},
  pages = {102370},
  doi = {10.1016/j.tre.2021.102370},
  url = {https://doi.org/10.1016/j.tre.2021.102370}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.tre.2021.102370) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.tre.2021.102370)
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
