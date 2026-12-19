# Drone Bases and Response Delays for Opioid Overdose Requests

**English** · [简体中文](README.md#chinese)

**P0018** · Emergency Response

Unmanned Aerial Vehicles. Select drone bases, the fleet at each base, and coverage areas to control response delays.

**Source paper:** Drone-Delivery Network for Opioid Overdose: Nonlinear Integer Queueing-Optimization Models and Methods

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0018 mathematical model, page 1 of 2](assets/mathematical_model/page-01.svg)

![P0018 mathematical model, page 2 of 2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

An emergency service locates drone bases to respond to opioid overdose requests. It chooses which candidate bases to open, assigns each demand location to an eligible base, and gives each open base either one or two drones. Coverage eligibility, a limit on open bases, a fixed drone total, and workload margins constrain the design. Request frequencies, travel distances, and service durations jointly affect response delays. The service seeks a lower overall response measure that combines flight time and workload-related waiting while satisfying these resource requirements.
<!-- benchmark:scenario-summary:end -->


Each large instance contains a single closed service ring with 500,000, 500,001 or 500,002 positive-demand regions. Every region can dispatch to its own or its next base, giving 1,000,000, 1,000,002 or 1,000,004 selectable assignment variables. All bases share one standby fleet. A full-ring dynamic program and fleet prices give a global bound. Gurobi checks the original model in sections using the shared boundaries and allocated fleet. All-own-base, all-next-base and two alternating assignments are verified against the original queue and reserve constraints.

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Lejeune, Miguel A.; Ma, Wenbo. (2025). Drone-Delivery Network for Opioid Overdose: Nonlinear Integer Queueing-Optimization Models and Methods. Operations Research, 73(1), 86–108. [DOI: 10.1287/opre.2022.0489](https://doi.org/10.1287/opre.2022.0489)

```bibtex
@article{P0018,
  author = {Lejeune, Miguel A. and Ma, Wenbo},
  title = {{Drone-Delivery Network for Opioid Overdose: Nonlinear Integer Queueing-Optimization Models and Methods}},
  journal = {Operations Research},
  year = {2025},
  volume = {73},
  number = {1},
  pages = {86--108},
  doi = {10.1287/opre.2022.0489},
  url = {https://doi.org/10.1287/opre.2022.0489}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/opre.2022.0489) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/opre.2022.0489)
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
