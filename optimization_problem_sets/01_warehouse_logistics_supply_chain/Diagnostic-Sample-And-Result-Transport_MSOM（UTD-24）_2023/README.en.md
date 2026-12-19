# Daily Transport and Processing of Diagnostic Samples and Results

**English** · [简体中文](README.md#chinese)

**P0008** · Warehousing, Logistics and Supply Chains

**Source paper:** Redesigning Sample Transportation in Malawi Through Improved Data Sharing and Daily Route Optimization

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0008 mathematical model, page 1 of 3](assets/mathematical_model_en/page-01.svg)

![P0008 mathematical model, page 2 of 3](assets/mathematical_model_en/page-02.svg)

![P0008 mathematical model, page 3 of 3](assets/mathematical_model_en/page-03.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A health-service manager plans daily courier routes to move diagnostic samples from health facilities through a district hub to a laboratory and return the results. Courier availability, route stops, mileage limits, and travel budgets restrict the routes, and laboratory trips must pass through the hub. Samples and results also wait for registration and testing, while visits transport only stock ready from the previous day. Using known arrivals and processing calendars, the manager aims to reduce accumulated waiting throughout the process and unfinished work remaining at the planning horizon.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Gibson, Emma; Deo, Sarang; Jónasson, Jónas Oddur; Kachule, Mphatso; Palamountain, Kara. (2023). Redesigning Sample Transportation in Malawi Through Improved Data Sharing and Daily Route Optimization. Manufacturing & Service Operations Management, 25(4), 1209–1226. [DOI: 10.1287/msom.2022.1182](https://doi.org/10.1287/msom.2022.1182)

```bibtex
@article{P0008,
  author = {Gibson, Emma and Deo, Sarang and J{\'{o}}nasson, J{\'{o}}nas Oddur and Kachule, Mphatso and Palamountain, Kara},
  title = {{Redesigning Sample Transportation in Malawi Through Improved Data Sharing and Daily Route Optimization}},
  journal = {Manufacturing \& Service Operations Management},
  year = {2023},
  volume = {25},
  number = {4},
  pages = {1209--1226},
  doi = {10.1287/msom.2022.1182},
  url = {https://doi.org/10.1287/msom.2022.1182}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/msom.2022.1182) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/msom.2022.1182)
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
