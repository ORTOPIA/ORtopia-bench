# Day-Ahead Paratransit Itineraries and Subsequent Route Adjustments

**English** · [简体中文](README.md#chinese)

**P0015** · Public Transit and Shared Mobility

**Source paper:** Activated Benders Decomposition for Day-Ahead Paratransit Itinerary Planning

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0015 mathematical model, page 1 of 1](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A paratransit planner selects a limited number of master itineraries before the operating situation is known, ensuring the required coverage of the overall route collection. Once conditions become clear, the planner chooses direct route use, insertions, permitted removal or balancing actions, and connections between routes. Unscheduled routes must be handled exactly once, and adjustments must respect the available itinerary memberships and connections. The aim is to minimize advance itinerary-selection costs together with the expected cost of subsequent route operation and adjustments across the possible situations.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Cummings, Kayla; Jacquillat, Alexandre; Vaze, Vikrant. (2026). Activated Benders Decomposition for Day-Ahead Paratransit Itinerary Planning. INFORMS Journal on Computing, 38(1), 126–149. [DOI: 10.1287/ijoc.2023.0311](https://doi.org/10.1287/ijoc.2023.0311)

```bibtex
@article{P0015,
  author = {Cummings, Kayla and Jacquillat, Alexandre and Vaze, Vikrant},
  title = {{Activated Benders Decomposition for Day-Ahead Paratransit Itinerary Planning}},
  journal = {INFORMS Journal on Computing},
  year = {2026},
  volume = {38},
  number = {1},
  pages = {126--149},
  doi = {10.1287/ijoc.2023.0311},
  url = {https://doi.org/10.1287/ijoc.2023.0311}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/ijoc.2023.0311) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/ijoc.2023.0311)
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
