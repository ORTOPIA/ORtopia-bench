# Passenger Queues and Vehicle-Chaining Times for Booked Bus Service

**English** · [简体中文](README.md#chinese)

**P0110** · Public Transit and Shared Mobility

**Source paper:** Real-time scheduling optimization for autonomous public transport vehicles to meet booking demands

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0110 mathematical model, page 1 of 1](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

The three large cases schedule 2,500, 2,501 and 2,502 consecutive trips on one route. A 16-vehicle fleet shares a depot where a vehicle can wait up to 72 hours before its next assignment. Every counted connection can appear in a complete feasible fleet schedule. The generator searches timetables and passenger assignments, then solves the vehicle matching for the attained timetable in Gurobi. Global timetable optimality remains open. Reproduce the first case with `python generator.py --level large --size 466 --trips 2500 --weekend-depot --seed 20261122 --time-limit 3600 --out generated/I001`.

A reservation-based bus operator sets stop arrival and departure times for fixed round trips and links those trips into duties for a limited fleet. Boarding gives priority to reservations, then arrival order, while passengers remain queued if seats are unavailable. Actual boarding and alighting volumes determine dwell times. All passengers must complete their journeys within capacity, headway, operating-horizon, and layover requirements. The plan balances passenger waiting, regular departures, and useful connections between vehicle duties.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Cao, Zhichao; (Avi) Ceder, Avishai; Zhang, Silin. (2025). Real-time scheduling optimization for autonomous public transport vehicles to meet booking demands. Transportation Research Part E: Logistics and Transportation Review, 200, Article 104202. [DOI: 10.1016/j.tre.2025.104202](https://doi.org/10.1016/j.tre.2025.104202)

```bibtex
@article{P0110,
  author = {Cao, Zhichao and (Avi) Ceder, Avishai and Zhang, Silin},
  title = {{Real-time scheduling optimization for autonomous public transport vehicles to meet booking demands}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2025},
  volume = {200},
  pages = {104202},
  doi = {10.1016/j.tre.2025.104202},
  url = {https://doi.org/10.1016/j.tre.2025.104202}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.tre.2025.104202) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.tre.2025.104202)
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
