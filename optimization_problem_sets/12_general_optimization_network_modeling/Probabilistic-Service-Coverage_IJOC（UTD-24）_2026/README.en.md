# Selecting Coverage Actions for Finite Demand Scenarios

**English** · [简体中文](README.md#chinese)

**P0432** · General Optimization and Network Modeling

**Source paper:** Towards Large-Scale Probabilistic Set Covering Problems: An Efficient Benders Decomposition Approach

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0432 mathematical model, page 1 of 1](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A coverage planner selects measures to serve demand scenarios with different probabilities. Each scenario may require several service components simultaneously, and it counts toward the reliability target only when all required components receive sufficient coverage. The planner balances the costs of measures against the required probability of meeting complete scenario demand. The objective is to minimize the total cost of the selected measures while achieving that joint-coverage probability.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language. This paper has been formally published online by the journal (Articles in Advance); volume, issue and page numbers have not yet been assigned.

Lv, Wei; Chen, Wei-Kun; Chen, Yi-Long; Dai, Yu-Hong. (2026). Towards Large-Scale Probabilistic Set Covering Problems: An Efficient Benders Decomposition Approach. INFORMS Journal on Computing. Advance online publication (Articles in Advance). [DOI: 10.1287/ijoc.2025.1307](https://doi.org/10.1287/ijoc.2025.1307)

```bibtex
@article{P0432,
  author = {Lv, Wei and Chen, Wei-Kun and Chen, Yi-Long and Dai, Yu-Hong},
  title = {{Towards Large-Scale Probabilistic Set Covering Problems: An Efficient Benders Decomposition Approach}},
  journal = {INFORMS Journal on Computing},
  year = {2026},
  note = {Advance online publication (Articles in Advance)},
  doi = {10.1287/ijoc.2025.1307},
  url = {https://doi.org/10.1287/ijoc.2025.1307}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/ijoc.2025.1307) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/ijoc.2025.1307) · [INFORMS publisher](https://pubsonline.informs.org/doi/10.1287/ijoc.2025.1307)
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

A single action portfolio covers 190,000 to 190,002 components under 570,000 to 570,006 sampled demand scenarios. The generator stores the original coverage rows as sparse indices. Identical scenarios share a decision with their full combined probability. The solver starts with a cost-weighted coverage design and searches the complete integer model. Each released solution was captured from its own Gurobi callback and replayed against the original scenarios. All three searches had a 3,600-second limit and stopped at the shared worker’s 3 GiB memory ceiling. Each solution records the native lower bound and an independently certified component-price lower bound.
