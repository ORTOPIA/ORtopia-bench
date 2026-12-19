# Planning HIV Screening, Testing, and Care Resources in a Health System

**English** · [简体中文](README.md#chinese)

**P0172** · Healthcare

**Source paper:** Planning for HIV Screening, Testing, and Care at the Veterans Health Administration

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0172 mathematical model, page 1 of 2](assets/mathematical_model/page-01.svg)

![P0172 mathematical model, page 2 of 2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

The three large cases use a coupled extension. The original two risk groups, 14 health states, three service centers and two-year budgets remain in the model. Registered outpatient panels share one workforce across eight hourly sessions on each of 21 working days per month. Each panel receives its original share of primary-care referrals. The cases have 512, 514 and 516 panels per risk group. The original patient-flow and staffing solve is followed by a booking LP that exchanges appointments across pairs of panels and sessions. A submission may specify the full booking distribution for every panel.

A veterans’ health system plans HIV screening, test-result delivery, monitoring, and treatment over several years, together with staffing in primary care, laboratories, and specialty care. Health states and service queues evolve monthly for different risk groups, while long-term staffing remains fixed. Annual budgets are enforced separately, and workloads must fit each location’s staffing capacity. Using the specified approximate planning assessment, the system coordinates screening and care resources to improve cumulative quality-of-life benefit over the horizon.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Deo, Sarang; Rajaram, Kumar; Rath, Sandeep; Karmarkar, Uday S.; Goetz, Matthew B. (2015). Planning for HIV Screening, Testing, and Care at the Veterans Health Administration. Operations Research, 63(2), 287–304. [DOI: 10.1287/opre.2015.1353](https://doi.org/10.1287/opre.2015.1353)

```bibtex
@article{P0172,
  author = {Deo, Sarang and Rajaram, Kumar and Rath, Sandeep and Karmarkar, Uday S. and Goetz, Matthew B.},
  title = {{Planning for HIV Screening, Testing, and Care at the Veterans Health Administration}},
  journal = {Operations Research},
  year = {2015},
  volume = {63},
  number = {2},
  pages = {287--304},
  doi = {10.1287/opre.2015.1353},
  url = {https://doi.org/10.1287/opre.2015.1353}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/opre.2015.1353) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/opre.2015.1353)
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
