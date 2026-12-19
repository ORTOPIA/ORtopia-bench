# Truck and Delivery Robot Rendezvous Planning

**English** · [简体中文](README.md#chinese)

**P0177** · Warehousing, Logistics and Supply Chains

**Source paper:** Optimization and analysis of a robot-assisted last mile delivery system

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0177 mathematical model, page 1 of 1](assets/mathematical_model_en/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A delivery operator uses one truck and one delivery robot, departing together from a depot and returning together. The tour consists of coordinated operations in which they separate to serve customers and then meet again; the robot has limited parcel capacity and can ride on the truck when not deployed. Each operation lasts until the slower participant finishes, including customer service and robot handling. The operator seeks a connected plan covering all customers with the shortest total delivery time.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Simoni, Michele D.; Kutanoglu, Erhan; Claudel, Christian G. (2020). Optimization and analysis of a robot-assisted last mile delivery system. Transportation Research Part E: Logistics and Transportation Review, 142, Article 102049. [DOI: 10.1016/j.tre.2020.102049](https://doi.org/10.1016/j.tre.2020.102049)

```bibtex
@article{P0177,
  author = {Simoni, Michele D. and Kutanoglu, Erhan and Claudel, Christian G.},
  title = {{Optimization and analysis of a robot-assisted last mile delivery system}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2020},
  volume = {142},
  pages = {102049},
  doi = {10.1016/j.tre.2020.102049},
  url = {https://doi.org/10.1016/j.tre.2020.102049}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.tre.2020.102049) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.tre.2020.102049)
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
