# Energy-Conserving Routes and Charging for Different Electric Vehicles

**English** · [简体中文](README.md#chinese)

**P0160** · Warehousing, Logistics and Supply Chains

Energy and Infrastructure. Coordinate vehicle or flight service plans with replenishment plans, choosing charging times, durations, or energy quantities.

**Source paper:** Saving energy with eco-friendly routing of an electric vehicle fleet

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0160 mathematical model, page 1 of 2](assets/mathematical_model_en/page-01.svg)

![P0160 mathematical model, page 2 of 2](assets/mathematical_model_en/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

An electric-fleet operator routes vehicles to serve every customer and decides whether to charge at customer locations or intermediate stations. Vehicles differ in payload, battery, and charging capabilities, while travel times and expected energy consumption depend on the time period. Each vehicle must return to the depot on time and maintain acceptable battery levels, allowing for charging duration and later depot replenishment. The operator coordinates routes and charging quantities to minimize total driving energy consumption.
<!-- benchmark:scenario-summary:end -->


A shared fleet of 800, 801 or 802 EVs serves two customers and one charging stop per delivery region. Vehicles can exchange regions with the same payload, and both visit orders meet battery and return-time limits. Counting only road arcs the vehicles can actually traverse gives 1,250,032, 1,167,544 and 1,175,344 selectable decisions. Gurobi solves the fleet-wide assignment of vehicles, regions and tour orientations. The checker then verifies travel, connectivity, payload, battery levels, charging requirements and time against the original model.

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Woo, Soomin; Choi, Eric Yongkeun; Moura, Scott J.; Borrelli, Francesco. (2024). Saving energy with eco-friendly routing of an electric vehicle fleet. Transportation Research Part E: Logistics and Transportation Review, 189, Article 103644. [DOI: 10.1016/j.tre.2024.103644](https://doi.org/10.1016/j.tre.2024.103644)

```bibtex
@article{P0160,
  author = {Woo, Soomin and Choi, Eric Yongkeun and Moura, Scott J. and Borrelli, Francesco},
  title = {{Saving energy with eco-friendly routing of an electric vehicle fleet}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2024},
  volume = {189},
  pages = {103644},
  doi = {10.1016/j.tre.2024.103644},
  url = {https://doi.org/10.1016/j.tre.2024.103644}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.tre.2024.103644) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.tre.2024.103644)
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
