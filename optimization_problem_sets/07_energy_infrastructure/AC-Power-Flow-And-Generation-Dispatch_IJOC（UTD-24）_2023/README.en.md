# Generation and branch flows in an alternating-current network

**English** · [简体中文](README.md#chinese)

**P0176** · Energy and Infrastructure

**Source paper:** Solving AC Optimal Power Flow with Discrete Decisions to Global Optimality

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0176 mathematical model, page 1 of 1](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A grid operator schedules active and reactive generation, bus voltages, and branch flows for a given alternating-current network. Every bus must satisfy power balance, branches must remain within thermal ratings, and generator outputs, voltage magnitudes, and angle relationships must meet their permitted ranges. Voltages and power flows are physically linked rather than independent choices. The operator seeks the lowest total generation cost while satisfying all of these operating requirements together.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Aigner, Kevin-Martin; Burlacu, Robert; Liers, Frauke; Martin, Alexander. (2023). Solving AC Optimal Power Flow with Discrete Decisions to Global Optimality. INFORMS Journal on Computing, 35(2), 458–474. [DOI: 10.1287/ijoc.2023.1270](https://doi.org/10.1287/ijoc.2023.1270)

```bibtex
@article{P0176,
  author = {Aigner, Kevin-Martin and Burlacu, Robert and Liers, Frauke and Martin, Alexander},
  title = {{Solving AC Optimal Power Flow with Discrete Decisions to Global Optimality}},
  journal = {INFORMS Journal on Computing},
  year = {2023},
  volume = {35},
  number = {2},
  pages = {458--474},
  doi = {10.1287/ijoc.2023.1270},
  url = {https://doi.org/10.1287/ijoc.2023.1270}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/ijoc.2023.1270) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/ijoc.2023.1270)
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

## Million-variable large instances

Generators receive distinct real-power dispatch instructions on one connected AC network. AC balance and generator limits couple the dispatches. The direct count below uses active generation alone. The three cases have at least 1,000,008, 1,016,008, 1,032,008 direct decision variables, respectively.

```bash
python generator.py --scale large --connected-ac --size 125001 --seed 20261761 --time-limit 3600 --out generated/I001
```
