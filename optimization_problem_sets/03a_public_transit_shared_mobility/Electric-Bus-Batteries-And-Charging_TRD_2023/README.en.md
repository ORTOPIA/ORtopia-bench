# Battery Selection and Stop Charging for an Entire Bus Fleet

**English** · [简体中文](README.md#chinese)

**P0052** · Public Transit and Shared Mobility

Energy and Infrastructure. Plan bus charging infrastructure by choosing charger equipment, quantities, or locations.

**Source paper:** Optimization framework for integrated battery electric bus planning and charging scheduling

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0052 mathematical model, page 1 of 2](assets/mathematical_model/page-01.svg)

![P0052 mathematical model, page 2 of 2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A bus operator selects battery sizes for all vehicles on existing routes, chooses charger types and quantities at terminals, and schedules charging during known stops. Trip sequences and charging windows are fixed. Planning uses an upper consumption estimate for each trip, with charging reduced when actual consumption is lower. Batteries must stay within permitted charge levels, while charging respects available stopping time, charger counts, and station power capacity. The objective is to minimize annual battery and charging infrastructure costs, maintenance, daytime electricity purchases, and peak and off-peak demand charges.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Gairola, Pranav; Nezamuddin, N. (2023). Optimization framework for integrated battery electric bus planning and charging scheduling. Transportation Research Part D: Transport and Environment, 118, Article 103697. [DOI: 10.1016/j.trd.2023.103697](https://doi.org/10.1016/j.trd.2023.103697)

```bibtex
@article{P0052,
  author = {Gairola, Pranav and Nezamuddin, N.},
  title = {{Optimization framework for integrated battery electric bus planning and charging scheduling}},
  journal = {Transportation Research Part D: Transport and Environment},
  year = {2023},
  volume = {118},
  pages = {103697},
  doi = {10.1016/j.trd.2023.103697},
  url = {https://doi.org/10.1016/j.trd.2023.103697}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trd.2023.103697) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trd.2023.103697)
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
