# Resilient distribution-grid and control-network investment

**English** · [简体中文](README.md#chinese)

**P0165** · Energy and Infrastructure

Information and Quantum Technology. Choose construction or hardening investments in the control communication network to provide connectivity for remote control.

**Source paper:** Communication-Constrained Expansion Planning for Resilient Distribution Systems

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0165 mathematical model, page 1 of 4](assets/mathematical_model/page-01.svg)

![P0165 mathematical model, page 2 of 4](assets/mathematical_model/page-02.svg)

![P0165 mathematical model, page 3 of 4](assets/mathematical_model/page-03.svg)

![P0165 mathematical model, page 4 of 4](assets/mathematical_model/page-04.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A utility jointly plans investments in distribution and control-communication networks, selecting new lines, switches, generators, and hardening measures. Equipment operation after damage depends on both electrical availability and communication access to its controls. Every specified damage scenario must meet minimum service shares for critical demand and overall demand while respecting voltage, line-capacity, and network-operating requirements. The utility seeks the least costly investment plan that provides these resilience guarantees across all scenarios.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Byeon, Geunyeong; Van Hentenryck, Pascal; Bent, Russell; Nagarajan, Harsha. (2020). Communication-Constrained Expansion Planning for Resilient Distribution Systems. INFORMS Journal on Computing, 32(4), 968–985. [DOI: 10.1287/ijoc.2019.0899](https://doi.org/10.1287/ijoc.2019.0899)

```bibtex
@article{P0165,
  author = {Byeon, Geunyeong and Van Hentenryck, Pascal and Bent, Russell and Nagarajan, Harsha},
  title = {{Communication-Constrained Expansion Planning for Resilient Distribution Systems}},
  journal = {INFORMS Journal on Computing},
  year = {2020},
  volume = {32},
  number = {4},
  pages = {968--985},
  doi = {10.1287/ijoc.2019.0899},
  url = {https://doi.org/10.1287/ijoc.2019.0899}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/ijoc.2019.0899) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/ijoc.2019.0899) · [INFORMS publisher](https://pubsonline.informs.org/doi/10.1287/ijoc.2019.0899)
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
