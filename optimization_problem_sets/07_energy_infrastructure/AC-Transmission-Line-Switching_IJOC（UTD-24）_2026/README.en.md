# Transmission Line Switching and Generation Planning

**English** · [简体中文](README.md#chinese)

**P0026** · Energy and Infrastructure

**Source paper:** Tightening Quadratic Convex Relaxations for the Alternating Current Optimal Transmission Switching Problem

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0026 mathematical model, page 1 of 3](assets/mathematical_model/page-01.svg)

![P0026 mathematical model, page 2 of 3](assets/mathematical_model/page-02.svg)

![P0026 mathematical model, page 3 of 3](assets/mathematical_model/page-03.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A grid operator jointly chooses generator outputs and which transmission lines remain connected, arranging power transfers to serve demand at each bus. Generator limits, voltage ranges, angle differences, line ratings, and current limits constrain the network, and disconnected lines carry no power. The task uses specified approximate electrical relationships to assess operation. It also accounts for how disconnecting certain zero-demand leaf buses affects fixed generation charges. The objective is to minimize total generation cost within this electrical assessment.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Guo, Cheng; Nagarajan, Harsha; Bodur, Merve. (2026). Tightening Quadratic Convex Relaxations for the Alternating Current Optimal Transmission Switching Problem. INFORMS Journal on Computing, 38(3), 921–942. [DOI: 10.1287/ijoc.2023.0236](https://doi.org/10.1287/ijoc.2023.0236)

```bibtex
@article{P0026,
  author = {Guo, Cheng and Nagarajan, Harsha and Bodur, Merve},
  title = {{Tightening Quadratic Convex Relaxations for the Alternating Current Optimal Transmission Switching Problem}},
  journal = {INFORMS Journal on Computing},
  year = {2026},
  volume = {38},
  number = {3},
  pages = {921--942},
  doi = {10.1287/ijoc.2023.0236},
  url = {https://doi.org/10.1287/ijoc.2023.0236}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/ijoc.2023.0236) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/ijoc.2023.0236)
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
