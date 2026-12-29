# Scheduling Locker Deliveries and Empty Drone Repositioning

**English** · [简体中文](README.zh-CN.md)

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
| [mathematical_model.tex](mathematical_model.tex) | Mathematical model |
| [generator.py](generator.py) | Instance generation |
| [data_instances](data_instances/) | Small, medium, large and empirical inputs in the small, medium, large and real directories |
| [problem_description/with_symbols](problem_description/with_symbols) | Symbolic descriptions in Chinese and English |
| [problem_description/without_symbols](problem_description/without_symbols) | Plain-language descriptions in Chinese and English |
| [solver_code](solver_code) | Solvers and feasibility checking |

Run `python generator.py --help` in the problem directory for generation options. Solver code is in `solver_code/`. Use [check_feasibility.py](solver_code/check_feasibility.py) for feasibility checks.


<!-- benchmark:standard-submission:start -->
Run [prepare.py](../../../prepare.py) from the repository root with the problem ID, tier and case ID. Use the returned `solution_template.json`. The script selects a template in the instance directory or `solutions/<tier>/<case>/` before using the [problem template](solution_template.json). Fill in your decisions, keep any instance hash matched to the selected file and remove the `template` flag if present.
<!-- benchmark:standard-submission:end -->


The large tier uses one shared drone fleet with more than a thousand locker sites. Divide the Euclidean distance between stored coordinates by `coordinate_divisor`, round up to whole metres, and divide by 1,000 for the kilometre objective. Empty flights must meet the connectivity constraints. Each schedule must satisfy release times, parking limits and task coverage requirements.
