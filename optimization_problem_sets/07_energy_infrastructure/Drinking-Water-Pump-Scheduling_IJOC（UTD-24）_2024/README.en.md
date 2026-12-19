# Scheduling Pumps and Water Flows with Reference-Point Checks

**English** · [简体中文](README.md#chinese)

**P0208** · Energy and Infrastructure

**Source paper:** Polyhedral Relaxations for Optimal Pump Scheduling of Potable Water Distribution Networks

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0208 mathematical model, page 1 of 3](assets/mathematical_model/page-01.svg)

![P0208 mathematical model, page 2 of 3](assets/mathematical_model/page-02.svg)

![P0208 mathematical model, page 3 of 3](assets/mathematical_model/page-03.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A drinking-water operator uses a prescribed hydraulic approximation to schedule pumps, valves, pipe flows, and tank storage over several operating intervals. The plan must meet demand, balance flows, respect head and flow limits, and restore at least the initial tank storage by the end. Pump start limits and minimum running and stopping periods also apply. Reference-point bounds assess pipe losses and pump heads. The objective is to minimize pumping electricity costs under these operating requirements.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Tasseff, Byron; Bent, Russell; Coffrin, Carleton; Barrows, Clayton; Sigler, Devon; Stickel, Jonathan; Zamzam, Ahmed S.; Liu, Yang; Van Hentenryck, Pascal. (2024). Polyhedral Relaxations for Optimal Pump Scheduling of Potable Water Distribution Networks. INFORMS Journal on Computing, 36(4), 1040–1063. [DOI: 10.1287/ijoc.2022.0233](https://doi.org/10.1287/ijoc.2022.0233)

```bibtex
@article{P0208,
  author = {Tasseff, Byron and Bent, Russell and Coffrin, Carleton and Barrows, Clayton and Sigler, Devon and Stickel, Jonathan and Zamzam, Ahmed S. and Liu, Yang and Van Hentenryck, Pascal},
  title = {{Polyhedral Relaxations for Optimal Pump Scheduling of Potable Water Distribution Networks}},
  journal = {INFORMS Journal on Computing},
  year = {2024},
  volume = {36},
  number = {4},
  pages = {1040--1063},
  doi = {10.1287/ijoc.2022.0233},
  url = {https://doi.org/10.1287/ijoc.2022.0233}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/ijoc.2022.0233) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/ijoc.2022.0233)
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

The large instances use a dual-feed extension (`coupled_extension`). The original 12-period radial network has at most 24 single-pump flow and on/off coordinates, and its branch withdrawals are prescribed. The new instances supply 10,417, 10,418 or 10,419 districts from the same reservoir, pump, storage tank and main. Each district has two pipes with different lengths and head loss, each with a physical valve. At least one feeder supplies the district in each of the 48 half-hour periods, and both may be used together. The original tank-level calibration, tariffs and daily demand profiles remain in force. Use `--dual-feed --size` to set the number of districts.


<!-- benchmark:standard-submission:start -->
Standard submission: all ten instances of this problem share [solution_template.json](solution_template.json) in the problem directory. In a copy, enter the SHA-256 of the selected instance file and your own decisions. Remove the top-level `template` marker and save as `my_solution.json`. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->
