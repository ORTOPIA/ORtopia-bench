# Coordinating Regional Traffic Signals Under Finite Road Storage

**English** · [简体中文](README.zh-CN.md)

**P0364** · Road Planning and Vehicle Control

**Source paper:** Adaptive Traffic Signal Control for large-scale scenario with Cooperative Group-based Multi-agent reinforcement learning

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0364 mathematical model, page 1 of 2](assets/mathematical_model_en/page-01.svg)

![P0364 mathematical model, page 2 of 2](assets/mathematical_model_en/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

Traffic managers coordinate signals across regions of a road network with random vehicle arrivals and limited road storage. Downstream congestion can block upstream departures. Using local and neighboring observations, each region chooses between prioritizing the approach with the most vehicles per unit of lane length and rotating through the prescribed phases. Minimum and maximum green times, yellow intervals, and all-red transitions must be respected, while blocked arrivals remain accounted for. The objective reduces average queues inside the network on the evaluation samples, with origin backlogs and unfinished journeys reported separately.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Wang, Tong; Cao, Jiahua; Hussain, Azhar. (2021). Adaptive Traffic Signal Control for large-scale scenario with Cooperative Group-based Multi-agent reinforcement learning. Transportation Research Part C: Emerging Technologies, 125, Article 103046. [DOI: 10.1016/j.trc.2021.103046](https://doi.org/10.1016/j.trc.2021.103046)

```bibtex
@article{P0364,
  author = {Wang, Tong and Cao, Jiahua and Hussain, Azhar},
  title = {{Adaptive Traffic Signal Control for large-scale scenario with Cooperative Group-based Multi-agent reinforcement learning}},
  journal = {Transportation Research Part C: Emerging Technologies},
  year = {2021},
  volume = {125},
  pages = {103046},
  doi = {10.1016/j.trc.2021.103046},
  url = {https://doi.org/10.1016/j.trc.2021.103046}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trc.2021.103046) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trc.2021.103046)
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
