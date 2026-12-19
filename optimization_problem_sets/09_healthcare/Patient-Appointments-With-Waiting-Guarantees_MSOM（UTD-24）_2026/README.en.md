# Appointment Scheduling with Attendance Uncertainty and Waiting Guarantees

**English** · [简体中文](README.md#chinese)

**P0023** · Healthcare

**Source paper:** Robust Appointment Scheduling with Waiting Time Guarantees

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0023 mathematical model, page 1 of 2](assets/mathematical_model/page-01.svg)

![P0023 mathematical model, page 2 of 2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A clinic chooses patient order and appointment times before learning who will attend. Each patient has a specified service duration and a promised maximum wait, and the schedule is evaluated using the prescribed attendance count and assessment cases. Closely spaced appointments can create excessive waiting, while wider spacing leaves staff idle and may extend the session. The clinic must honor individual waiting guarantees while minimizing a common upper limit on idle-time and overtime costs across those cases, balancing service commitments against staff utilization.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Bauerhenne, Carolin; Kolisch, Rainer; Schulz, Andreas S. (2026). Robust Appointment Scheduling with Waiting Time Guarantees. Manufacturing & Service Operations Management, 28(3), 995–1009. [DOI: 10.1287/msom.2024.0852](https://doi.org/10.1287/msom.2024.0852)

```bibtex
@article{P0023,
  author = {Bauerhenne, Carolin and Kolisch, Rainer and Schulz, Andreas S.},
  title = {{Robust Appointment Scheduling with Waiting Time Guarantees}},
  journal = {Manufacturing \& Service Operations Management},
  year = {2026},
  volume = {28},
  number = {3},
  pages = {995--1009},
  doi = {10.1287/msom.2024.0852},
  url = {https://doi.org/10.1287/msom.2024.0852}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/msom.2024.0852) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/msom.2024.0852)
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

One clinic calendar assigns each attending patient to one position. Each patient-position pair represents a binary assignment in the original model. The native model jointly handles the permutation and idle-time allocation. For an input with `permutation_calendar_layout`, submit a string `appointment_policy` and a numeric `objective`. The string encodes a JSON object with `order`, a permutation of the one-based patient IDs, and `appointments`, the n position times followed by the closing time. The checker reconstructs attendance, completions, idle intervals and breakpoints and enforces each individual waiting guarantee.
