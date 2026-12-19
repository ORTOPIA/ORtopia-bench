# Berths, quay cranes, vessel speeds and shore power

**English** · [简体中文](README.md#chinese)

**P0204** · Aviation, Railways and Maritime Ports

Energy and Infrastructure. Given vessel–berth shore-power compatibility, shipping companies choose hourly shore-power connections by comparing time-of-use electricity charges, alternative fuel costs, and port-fee discounts.

**Source paper:** Berth allocation and quay crane assignment considering the adoption of different green technologies

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0204 mathematical model, page 1 of 4](assets/mathematical_model_en/page-01.svg)

![P0204 mathematical model, page 2 of 4](assets/mathematical_model_en/page-02.svg)

![P0204 mathematical model, page 3 of 4](assets/mathematical_model_en/page-03.svg)

![P0204 mathematical model, page 4 of 4](assets/mathematical_model_en/page-04.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A port and shipping companies coordinate vessel arrivals, berths, cranes, and energy use. The port sets berth assignments, berthing and departure times, and hourly crane allocations. Shipping companies respond by choosing speeds, permitted fuels, and shore-power use that minimize their own operating costs. Vessel dimensions, handling volumes, crane availability, speed limits, and shore-power eligibility constrain the arrangements. Electricity tariffs and port-fee discounts also matter. The port evaluates delay penalties for green-technology vessel groups and the fleet overall while accounting for companies’ cost-minimizing responses.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Yu, Jingjing; Tang, Guolei; Voß, Stefan; Song, Xiangqun. (2023). Berth allocation and quay crane assignment considering the adoption of different green technologies. Transportation Research Part E: Logistics and Transportation Review, 176, Article 103185. [DOI: 10.1016/j.tre.2023.103185](https://doi.org/10.1016/j.tre.2023.103185)

```bibtex
@article{P0204,
  author = {Yu, Jingjing and Tang, Guolei and Vo{\ss}, Stefan and Song, Xiangqun},
  title = {{Berth allocation and quay crane assignment considering the adoption of different green technologies}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2023},
  volume = {176},
  pages = {103185},
  doi = {10.1016/j.tre.2023.103185},
  url = {https://doi.org/10.1016/j.tre.2023.103185}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.tre.2023.103185) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.tre.2023.103185)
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
