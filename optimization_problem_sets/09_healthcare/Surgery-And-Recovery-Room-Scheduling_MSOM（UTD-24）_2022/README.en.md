# No-Wait Surgery Scheduling with Fixed Operating and Recovery Capacity

**English** · [简体中文](README.md#chinese)

**P0012** · Healthcare

**Source paper:** Adaptive Capacity Planning for Ambulatory Surgery Centers

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0012 mathematical model, page 1 of 2](assets/mathematical_model/page-01.svg)

![P0012 mathematical model, page 2 of 2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

An ambulatory surgery center assigns rooms and start times for all patients using fixed numbers of operating and recovery rooms. Recovery must begin immediately when surgery finishes, so the two stages must be coordinated without an intervening wait. Rooms cannot serve patients simultaneously, each service must run for its full duration, and all treatment must finish within the planning horizon. The center schedules room use to reduce overtime beyond normal closing time. Capacity charges remain payable for the fixed rooms even when some are not used.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Youn, Seokjun; Geismar, H. Neil; Sriskandarajah, Chelliah; Tiwari, Vikram. (2022). Adaptive Capacity Planning for Ambulatory Surgery Centers. Manufacturing & Service Operations Management, 24(6), 3135–3157. [DOI: 10.1287/msom.2022.1109](https://doi.org/10.1287/msom.2022.1109)

```bibtex
@article{P0012,
  author = {Youn, Seokjun and Geismar, H. Neil and Sriskandarajah, Chelliah and Tiwari, Vikram},
  title = {{Adaptive Capacity Planning for Ambulatory Surgery Centers}},
  journal = {Manufacturing \& Service Operations Management},
  year = {2022},
  volume = {24},
  number = {6},
  pages = {3135--3157},
  doi = {10.1287/msom.2022.1109},
  url = {https://doi.org/10.1287/msom.2022.1109}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/msom.2022.1109) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/msom.2022.1109) · [INFORMS publisher](https://pubsonline.informs.org/doi/10.1287/msom.2022.1109)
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
Standard submission: all ten instances of this problem share [solution_template.json](solution_template.json) in the problem directory. In a copy, enter the SHA-256 of the selected instance file and your own decisions. Remove the top-level `template` marker and save as `my_solution.json`. For each patient and stage, enter the room and start time. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->

## Decisions and verification for large instances

All patients share the same operating and recovery rooms for the day. Recovery starts immediately after surgery. The decision count includes feasible patient, room and start-time bookings. For an input with `surgery_primal_layout`, submit `surgery_primal` and a numeric `objective`. The string contains every coordinate in `surgery_layout` order as little-endian float64 values, compressed with zlib and encoded in Base64. The checker recomputes room occupancy, immediate transfers and overtime.
