# Coordinating Regional Traffic Signals Under Finite Road Storage

**English** · [简体中文](README.md#chinese)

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

Traffic managers coordinate signals across regions of a road network with random vehicle arrivals and limited road storage. Downstream congestion can block upstream departures. Using local and neighboring observations, each region chooses between prioritizing the most occupied approach and rotating through the prescribed phases. Minimum and maximum green times, yellow intervals, and all-red transitions must be respected, while blocked arrivals remain accounted for. The objective reduces average queues inside the network on the evaluation samples, with origin backlogs and unfinished journeys reported separately.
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
