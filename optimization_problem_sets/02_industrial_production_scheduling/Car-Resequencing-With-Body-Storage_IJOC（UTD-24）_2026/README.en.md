# Production Sequencing, Storage-Lane Assignment and Assembly Coordination

**English** · [简体中文](README.md#chinese)

**P0020** · Industrial Production and Scheduling

**Source paper:** A Logic-Based Benders Decomposition for the Car Resequencing Problem with a Painted Body Storage

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0020 mathematical model, page 1 of 2](assets/mathematical_model/page-01.svg)

![P0020 mathematical model, page 2 of 2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A car manufacturer coordinates upstream production, storage-lane assignments for painted bodies, and the downstream assembly sequence within a shift. The plan must meet demand for every body, color, and configuration combination while limiting consecutive production of one color. Storage lanes have limited capacity and preserve first-in-first-out order, although cars from different lanes can be interleaved. Entries and exits may occur together and must agree with the assembly sequence. The manufacturer seeks fewer body and color changes upstream and smoother consumption of assembly options downstream.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Guo, Xinyi; Côté, Jean-François; Zhang, Canrong; Miao, Lixin. (2026). A Logic-Based Benders Decomposition for the Car Resequencing Problem with a Painted Body Storage. INFORMS Journal on Computing, 38(5), 1406–1421. [DOI: 10.1287/ijoc.2024.0904](https://doi.org/10.1287/ijoc.2024.0904)

```bibtex
@article{P0020,
  author = {Guo, Xinyi and C{\^{o}}t{\'{e}}, Jean-Fran{\c{c}}ois and Zhang, Canrong and Miao, Lixin},
  title = {{A Logic-Based Benders Decomposition for the Car Resequencing Problem with a Painted Body Storage}},
  journal = {INFORMS Journal on Computing},
  year = {2026},
  volume = {38},
  number = {5},
  pages = {1406--1421},
  doi = {10.1287/ijoc.2024.0904},
  url = {https://doi.org/10.1287/ijoc.2024.0904}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/ijoc.2024.0904) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/ijoc.2024.0904)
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

Each car can occupy a production slot. The two FIFO lanes share paint-change and release constraints. The three cases have at least 1,000,000, 1,008,016, 1,016,064 direct decision variables, respectively.

```bash
python generator.py --scale large --car-wave --size 1000 --seed 20260201 --time-limit 3600 --out generated/I001
```
