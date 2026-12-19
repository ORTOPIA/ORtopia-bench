# Multimode high-speed rail freight planning

**English** · [简体中文](README.md#chinese)

**P0353** · Aviation, Railways and Maritime Ports

Warehousing, Logistics and Supply Chains. Assign freight orders with different origins and destinations to train services while organizing rail freight capacity.

**Source paper:** Integrated optimization for high-speed railway express system with multiple modes

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0353 mathematical model, page 1 of 2](assets/mathematical_model/page-01.svg)

![P0353 mathematical model, page 2 of 2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A rail freight operator allocates commodity demand among spare passenger-train capacity, reserved carriages, and dedicated freight trains. It chooses reservations, freight-train activation and departure times, and transport paths. Commodity compatibility, readiness and delivery deadlines, station and train capacities, handling capability, and connection capacities constrain the plan. Some demand may be declined at a penalty. The objective maximizes revenue after handling, distance-based transport, carriage reservation, freight-train activation, waiting, and rejection costs for the given demand scenario.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Zhen, Lu; Zhang, Nianzu; Yang, Zhiyuan. (2023). Integrated optimization for high-speed railway express system with multiple modes. Transportation Research Part E: Logistics and Transportation Review, 180, Article 103336. [DOI: 10.1016/j.tre.2023.103336](https://doi.org/10.1016/j.tre.2023.103336)

```bibtex
@article{P0353,
  author = {Zhen, Lu and Zhang, Nianzu and Yang, Zhiyuan},
  title = {{Integrated optimization for high-speed railway express system with multiple modes}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2023},
  volume = {180},
  pages = {103336},
  doi = {10.1016/j.tre.2023.103336},
  url = {https://doi.org/10.1016/j.tre.2023.103336}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.tre.2023.103336) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.tre.2023.103336)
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


The large tier models a single rail freight market. Two-tonne cargo classes compete across passenger, reserved-car and charter services for common station handling capacity. Constants are stored once and prices follow the class order in R. An original_rail_arrays_v1 solution gives loads and activation flags by mode and class. Station, rank and route arrays can state a constant_across_classes value. The checker reconstructs every original variable and recomputes the charter products, route times, capacities and objective terms.
