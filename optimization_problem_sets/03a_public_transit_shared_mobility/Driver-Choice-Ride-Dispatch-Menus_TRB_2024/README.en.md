# Order Menus for Drivers Who May Decline

**English** · [简体中文](README.md#chinese)

**P0111** · Public Transit and Shared Mobility

**Source paper:** Freelance drivers with a decline choice: Dispatch menus in on-demand mobility services for assortment optimization

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0111 mathematical model, page 1 of 1](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A mobility platform prepares an individual menu of unmatched orders for each idle driver during a dispatch window. Limits apply both to menu size and to how many drivers see each order. Drivers may choose one displayed order or decline altogether, with probabilities determined by order attractiveness and the appeal of declining. Multiple drivers choosing the same order count as only one successful match. The platform seeks to maximize the expected number of distinct orders matched.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Yang, Yue; Umboh, Seeun William; Ramezani, Mohsen. (2024). Freelance drivers with a decline choice: Dispatch menus in on-demand mobility services for assortment optimization. Transportation Research Part B: Methodological, 190, Article 103082. [DOI: 10.1016/j.trb.2024.103082](https://doi.org/10.1016/j.trb.2024.103082)

```bibtex
@article{P0111,
  author = {Yang, Yue and Umboh, Seeun William and Ramezani, Mohsen},
  title = {{Freelance drivers with a decline choice: Dispatch menus in on-demand mobility services for assortment optimization}},
  journal = {Transportation Research Part B: Methodological},
  year = {2024},
  volume = {190},
  pages = {103082},
  doi = {10.1016/j.trb.2024.103082},
  url = {https://doi.org/10.1016/j.trb.2024.103082}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trb.2024.103082) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trb.2024.103082)
<!-- benchmark:paper-citation:end -->

| File or directory | Contents |
| --- | --- |
| [paper.pdf](paper.pdf) | Source paper |
| [mathematical_model.tex](mathematical_model.tex) | Mathematical model |
| [generator.py](generator.py) | Single-file instance generation, solving and feasibility validation |
| [data_instances](data_instances/README.en.md) | Three small, four medium and three large cases, plus [three cold-start inputs](data_instances/medium_large/README.md) with 10,000–200,000 binary variables |
| [empirical_data](empirical_data/meituan_peak/README.md) | Meituan · 250 couriers and 200 orders in one peak-time snapshot, 50,000 binary offers |
| [Gurobi · 3,600 s](../../../benchmarks/gurobi-3600s/README.md) | Cold-start traces and replay for 1, 8 and 16 threads |
| [problem_description/with_symbols](problem_description/with_symbols) | Symbolic descriptions in Chinese and English |
| [problem_description/without_symbols](problem_description/without_symbols) | Plain-language descriptions in Chinese and English |
| [solver_code](solver_code) | Solvers and feasibility checking |

`generator.py` contains the instance construction, solver and feasibility validation code together with the required base data, and runs as a standalone file. Run `python generator.py --help` for scale, seed and output options. Install the third-party libraries used by the problem and configure a license for models using Gurobi.


Run the [Gurobi baseline](gurobi_menus_baseline.py) on large I001 with a one-hour budget using `python gurobi_menus_baseline.py data_instances/large/I001/instance.json 3600 NEW_DIRECTORY`. The default and maximum budget is 3600 seconds. Earlier runs with an 1800-second budget are recorded separately as historical comparisons.

<!-- benchmark:standard-submission:start -->
Use the [large menu template](solution_template.large.json) for the medium_large and large multi-exposure markets and the [original template](solution_template.json) for earlier instances. In a copy, enter the SHA-256 of the chosen instance and fill in your decisions. Remove the top-level `template` marker before submission.
<!-- benchmark:standard-submission:end -->
