# Flight Timing with Airport and Enroute Capacity Limits

**English** · [简体中文](README.md#chinese)

**P0071** · Aviation, Railways and Maritime Ports

**Source paper:** The Air Traffic Flow Management Problem with Enroute Capacities

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0071 mathematical model, page 1 of 1](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

Air traffic managers schedule flight departures, entry into successive airspace sectors, and airport arrivals along routes that have already been fixed. Airports limit the number of takeoffs and landings they can handle in each period, and airspace sectors limit how many flights can occupy them simultaneously. Allowed time windows, travel times between successive stages, and aircraft turnaround requirements must also be respected. The objective is to coordinate ground waiting and airborne operations to reduce total delay costs.
<!-- benchmark:scenario-summary:end -->


The three calendars schedule 333,340, 333,341 and 333,342 flights. Each flight can change its takeoff, shared-sector entry and landing, yielding 1,000,020, 1,000,023 and 1,000,026 adjustable operational events. Gurobi retains the original cumulative binary formulation. Its matrices are partitioned only where the possible takeoff, arrival and sector-occupancy windows across the boundary are disjoint on each resource. The entire calendar is replayed against both airports, sector occupancy, travel times and objective. Three alternative schedules move just takeoffs, just sector entries or just landings.

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Bertsimas, Dimitris; Patterson, Sarah Stock. (1998). The Air Traffic Flow Management Problem with Enroute Capacities. Operations Research, 46(3), 406–422. [DOI: 10.1287/opre.46.3.406](https://doi.org/10.1287/opre.46.3.406)

```bibtex
@article{P0071,
  author = {Bertsimas, Dimitris and Patterson, Sarah Stock},
  title = {{The Air Traffic Flow Management Problem with Enroute Capacities}},
  journal = {Operations Research},
  year = {1998},
  volume = {46},
  number = {3},
  pages = {406--422},
  doi = {10.1287/opre.46.3.406},
  url = {https://doi.org/10.1287/opre.46.3.406}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/opre.46.3.406) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/opre.46.3.406)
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
