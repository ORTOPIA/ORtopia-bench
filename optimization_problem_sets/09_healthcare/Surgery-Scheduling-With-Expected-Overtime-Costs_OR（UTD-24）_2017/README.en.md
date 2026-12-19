# Coordinating Surgery, Anesthesiologist and Operating-Room Schedules

**English** · [简体中文](README.md#chinese)

**P0181** · Healthcare

**Source paper:** Integrated Anesthesiologist and Room Scheduling for Surgeries: Methodology and Application

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0181 mathematical model, page 1 of 2](assets/mathematical_model/page-01.svg)

![P0181 mathematical model, page 2 of 2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A hospital jointly plans a day’s surgeries, assigning compatible anesthesiologists and operating rooms, setting planned starts, and deciding which standby staff and rooms to activate. Surgeries sharing staff or rooms must follow consistent sequences. Several duration samples are used to assess actual starts and overtime, while initial assignments and ordering remain common across samples. The hospital seeks to minimize room-opening and staff-activation costs together with average overtime costs, subject to resource availability and timing requirements.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Rath, Sandeep; Rajaram, Kumar; Mahajan, Aman. (2017). Integrated Anesthesiologist and Room Scheduling for Surgeries: Methodology and Application. Operations Research, 65(6), 1460–1478. [DOI: 10.1287/opre.2017.1634](https://doi.org/10.1287/opre.2017.1634)

```bibtex
@article{P0181,
  author = {Rath, Sandeep and Rajaram, Kumar and Mahajan, Aman},
  title = {{Integrated Anesthesiologist and Room Scheduling for Surgeries: Methodology and Application}},
  journal = {Operations Research},
  year = {2017},
  volume = {65},
  number = {6},
  pages = {1460--1478},
  doi = {10.1287/opre.2017.1634},
  url = {https://doi.org/10.1287/opre.2017.1634}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/opre.2017.1634) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/opre.2017.1634)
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
