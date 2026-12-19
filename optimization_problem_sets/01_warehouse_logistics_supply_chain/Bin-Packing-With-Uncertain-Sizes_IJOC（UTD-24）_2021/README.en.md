# Opening Containers and Assigning Items with Uncertain Sizes

**English** · [简体中文](README.md#chinese)

**P0029** · Warehousing, Logistics and Supply Chains

**Source paper:** Chance-Constrained Multiple Bin Packing Problem with an Application to Operating Room Planning

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0029 mathematical model, page 1 of 1](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A packing planner decides which candidate containers to open and assigns every item before its actual size is known. Each item must remain whole in one open container, and the same assignments apply across all size scenarios. Given joint size scenarios and their probabilities, the planner controls the capacity-overrun risk separately for each container rather than requiring every scenario to fit. Containers can face different sets of acceptable scenarios. The objective is to minimize fixed opening charges and item-assignment costs while meeting those individual risk limits.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Wang, Shanshan; Li, Jinlin; Mehrotra, Sanjay. (2021). Chance-Constrained Multiple Bin Packing Problem with an Application to Operating Room Planning. INFORMS Journal on Computing, 33(4), 1661–1677. [DOI: 10.1287/ijoc.2020.1010](https://doi.org/10.1287/ijoc.2020.1010)

```bibtex
@article{P0029,
  author = {Wang, Shanshan and Li, Jinlin and Mehrotra, Sanjay},
  title = {{Chance-Constrained Multiple Bin Packing Problem with an Application to Operating Room Planning}},
  journal = {INFORMS Journal on Computing},
  year = {2021},
  volume = {33},
  number = {4},
  pages = {1661--1677},
  doi = {10.1287/ijoc.2020.1010},
  url = {https://doi.org/10.1287/ijoc.2020.1010}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/ijoc.2020.1010) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/ijoc.2020.1010) · [INFORMS publisher](https://pubsonline.informs.org/doi/10.1287/ijoc.2020.1010)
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

Bins have the same physical capacity and item-specific assignment costs. Exchanging the contents of any two bins preserves all per-bin scenario probability requirements. The three cases have at least 1,000,000, 1,004,004, 1,008,016 direct decision variables, respectively.

```bash
python generator.py --tier large --common-bin-capacity --size 2000 --seed 20260291 --out generated
```
