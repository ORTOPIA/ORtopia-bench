# Appointment ordering and delay-risk control

**English** · [简体中文](README.md#chinese)

**P0431** · Healthcare

**Source paper:** Wasserstein Risk-Sensitive Appointment Scheduling Under Delay Constraints

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0431 mathematical model, page 1 of 2](assets/mathematical_model/page-01.svg)

![P0431 mathematical model, page 2 of 2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A clinic with one service resource schedules appointment times and the ordering of patient types while meeting the required count for each type. Observed scenarios describe uncertain service durations, whose accumulation can create delays and overtime. Appointments must remain ordered within the clinical horizon and satisfy type-specific delay tolerances after a robustness adjustment. Subject to these service requirements, the clinic seeks to reduce an overtime-risk measure that places particular emphasis on unfavorable outcomes.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language. This paper has been formally published online by the journal (Articles in Advance); volume, issue and page numbers have not yet been assigned.

Pang, Zhan; Wang, Shuming; Zhao, Jia. (2026). Wasserstein Risk-Sensitive Appointment Scheduling Under Delay Constraints. INFORMS Journal on Computing. Advance online publication (Articles in Advance). [DOI: 10.1287/ijoc.2024.0782](https://doi.org/10.1287/ijoc.2024.0782)

```bibtex
@article{P0431,
  author = {Pang, Zhan and Wang, Shuming and Zhao, Jia},
  title = {{Wasserstein Risk-Sensitive Appointment Scheduling Under Delay Constraints}},
  journal = {INFORMS Journal on Computing},
  year = {2026},
  note = {Advance online publication (Articles in Advance)},
  doi = {10.1287/ijoc.2024.0782},
  url = {https://doi.org/10.1287/ijoc.2024.0782}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/ijoc.2024.0782) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/ijoc.2024.0782) · [INFORMS publisher](https://pubsonline.informs.org/doi/10.1287/ijoc.2024.0782)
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

The large instances use one appointment schedule and 333,330 to 333,332 independently sampled service-duration scenarios. Set their count with `--scenarios`. All scenarios share the appointment sequence and times. With three appointment positions, each distinct patient-type sequence can be examined independently. The empirical upper-tail mean determines the earliest feasible integer time at each position and yields a certificate for the incumbent in the complete Gurobi scenario model.
