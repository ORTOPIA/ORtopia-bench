# Regular and On-Call Anesthesiologist Staffing Across Hospitals

**English** · [简体中文](README.md#chinese)

**P0025** · Healthcare

**Source paper:** Multilocation, Dynamic Staff Planning for a Healthcare System: Methodology and Application

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0025 mathematical model, page 1 of 2](assets/mathematical_model_en/page-01.svg)

![P0025 mathematical model, page 2 of 2](assets/mathematical_model_en/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A healthcare system staffs one surgery day across several hospitals. It first assigns regular anesthesiologists and selects an on-call roster, then decides whom to call and where to send them once hospital demand becomes known. Availability, regular-site eligibility, and rotation priorities limit staffing choices, while final billed hours remain uncertain even after demand is revealed. The system balances call-out charges, unused-roster payments, overtime from insufficient staffing, and idle time from excess staffing. Its goal is to limit total cost under adverse demand and workload conditions.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Rath, Sandeep; Rajaram, Kumar; Hudson, Mark E.; Mahajan, Aman. (2026). Multilocation, Dynamic Staff Planning for a Healthcare System: Methodology and Application. Operations Research, 74(1), 199–223. [DOI: 10.1287/opre.2023.0438](https://doi.org/10.1287/opre.2023.0438)

```bibtex
@article{P0025,
  author = {Rath, Sandeep and Rajaram, Kumar and Hudson, Mark E. and Mahajan, Aman},
  title = {{Multilocation, Dynamic Staff Planning for a Healthcare System: Methodology and Application}},
  journal = {Operations Research},
  year = {2026},
  volume = {74},
  number = {1},
  pages = {199--223},
  doi = {10.1287/opre.2023.0438},
  url = {https://doi.org/10.1287/opre.2023.0438}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/opre.2023.0438) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/opre.2023.0438)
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
