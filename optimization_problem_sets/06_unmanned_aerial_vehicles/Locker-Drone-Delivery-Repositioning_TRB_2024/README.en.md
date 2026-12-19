# Scheduling Locker Deliveries and Empty Drone Repositioning

**English** · [简体中文](README.md#chinese)

**P0408** · Unmanned Aerial Vehicles

**Source paper:** Minimizing the total travel distance for the locker-based drone delivery: A branch-and-cut-based method

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0408 mathematical model, page 1 of 1](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A drone operator must complete specified loaded delivery tasks between parcel-locker stations and arrange the empty repositioning flights needed to support them. Stations have different initial drone stocks and parking limits. Repositioning must provide drones where required without exceeding parking capacity at any time. Every loaded task is performed once, individual drone flights cannot overlap, and release, handling, and travel times must be respected. Because loaded mileage is fixed, the objective focuses on reducing additional empty-flight distance.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Zhu, Waiming; Hu, Xiaoxuan; Pei, Jun; Pardalos, Panos M. (2024). Minimizing the total travel distance for the locker-based drone delivery: A branch-and-cut-based method. Transportation Research Part B: Methodological, 184, Article 102950. [DOI: 10.1016/j.trb.2024.102950](https://doi.org/10.1016/j.trb.2024.102950)

```bibtex
@article{P0408,
  author = {Zhu, Waiming and Hu, Xiaoxuan and Pei, Jun and Pardalos, Panos M.},
  title = {{Minimizing the total travel distance for the locker-based drone delivery: A branch-and-cut-based method}},
  journal = {Transportation Research Part B: Methodological},
  year = {2024},
  volume = {184},
  pages = {102950},
  doi = {10.1016/j.trb.2024.102950},
  url = {https://doi.org/10.1016/j.trb.2024.102950}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trb.2024.102950) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trb.2024.102950)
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


The large tier uses one shared drone fleet with more than a thousand locker sites. Locker coordinates determine Euclidean flight distance. Connectivity flow enforces the original empty-flight cuts, and the returned serial flight schedule is checked against releases, parking limits, task coverage and the distance objective.
