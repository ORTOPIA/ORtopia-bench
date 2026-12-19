# Patient Appointment and Service Timing across Clinical Stations

**English** · [简体中文](README.md#chinese)

**P0001** · Healthcare

**Source paper:** Design of Patient Visit Itineraries in Tandem Systems

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0001 mathematical model, page 1 of 2](assets/mathematical_model_en/page-01.svg)

![P0001 mathematical model, page 2 of 2](assets/mathematical_model_en/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A hospital schedules appointments for patients who visit several clinical stations in a fixed order, with one server at each station. Service durations are uncertain, so one appointment schedule must accommodate different duration scenarios while coordinating patient readiness, completion at earlier stations, and staff availability. The hospital balances ordinary patient waiting, more usable breaks between visits, staff idle time, usable staff breaks, and overtime. It seeks to reduce their combined average cost across the given scenarios.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Liu, Nan; Wan, Guohua; Wang, Shan. (2024). Design of Patient Visit Itineraries in Tandem Systems. Manufacturing & Service Operations Management, 26(3), 972–991. [DOI: 10.1287/msom.2023.0134](https://doi.org/10.1287/msom.2023.0134)

```bibtex
@article{P0001,
  author = {Liu, Nan and Wan, Guohua and Wang, Shan},
  title = {{Design of Patient Visit Itineraries in Tandem Systems}},
  journal = {Manufacturing \& Service Operations Management},
  year = {2024},
  volume = {26},
  number = {3},
  pages = {972--991},
  doi = {10.1287/msom.2023.0134},
  url = {https://doi.org/10.1287/msom.2023.0134}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/msom.2023.0134) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/msom.2023.0134)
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

Two clinic stations serve the same patient queue. Submit an appointment at each station for every patient. The first appointment at station one is fixed at time zero. Five service scenarios share the roster. For large inputs, `clinic_appointments` contains two little-endian float64 times per patient, in input order, compressed with zlib and encoded in Base64. Include a numeric `objective`. The checker replays the earliest feasible service at each station and computes waiting, idle time and overtime in every scenario. A synchronized roster attains the overtime bound implied by total service time. Every remaining delay and excess-overtime term is nonnegative and carries a positive rate, so it vanishes in any optimal roster. Other feasible rosters are graded against the same original costs and constraints.
