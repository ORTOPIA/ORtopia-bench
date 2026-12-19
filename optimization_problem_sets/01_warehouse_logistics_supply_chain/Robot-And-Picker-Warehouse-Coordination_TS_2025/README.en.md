# Coordinated Warehouse Picking by Robots and Pickers

**English** · [简体中文](README.md#chinese)

**P0174** · Warehousing, Logistics and Supply Chains

**Source paper:** Optimizing Warehouse Operations with Autonomous Mobile Robots

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0174 mathematical model, page 1 of 3](assets/mathematical_model_en/page-01.svg)

![P0174 mathematical model, page 2 of 3](assets/mathematical_model_en/page-02.svg)

![P0174 mathematical model, page 3 of 3](assets/mathematical_model_en/page-03.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A warehouse assigns orders to mobile robots and sends human pickers to meet them at storage shelves. Planning jointly determines picking quantities, robot and picker routes, and the order in which robots receive service at each shelf. Stock availability, robot weight and volume capacities, and order limits must be respected. Robots may need to wait for a picker and for earlier shelf service to finish. The warehouse aims to bring the last robot to its route endpoint as early as possible.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Zhen, Lu; Tan, Zheyi; de Koster, René; He, Xueting; Wang, Shuaian; Wang, Huiwen. (2025). Optimizing Warehouse Operations with Autonomous Mobile Robots. Transportation Science, 59(5), 1130–1152. [DOI: 10.1287/trsc.2024.0800](https://doi.org/10.1287/trsc.2024.0800)

```bibtex
@article{P0174,
  author = {Zhen, Lu and Tan, Zheyi and de Koster, Ren{\'{e}} and He, Xueting and Wang, Shuaian and Wang, Huiwen},
  title = {{Optimizing Warehouse Operations with Autonomous Mobile Robots}},
  journal = {Transportation Science},
  year = {2025},
  volume = {59},
  number = {5},
  pages = {1130--1152},
  doi = {10.1287/trsc.2024.0800},
  url = {https://doi.org/10.1287/trsc.2024.0800}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/trsc.2024.0800) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/trsc.2024.0800)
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

Two robots and one picker jointly serve all racks, with two orders per rack. Assigning one order to each robot lets all three resources follow any common rack permutation, waiting while the picker handles the two robots in sequence at each stop. With n racks at least 3n(n−1) original directed resource-specific rack-to-rack route choices can change. The reference `warehouse_plan` retains the route, order, synchronization and stock coordinates.
