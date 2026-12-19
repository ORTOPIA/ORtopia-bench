# Scheduling Three Generators for Normal Operation and One Outage

**English** · [简体中文](README.md#chinese)

**P0210** · Energy and Infrastructure

**Source paper:** A Surrogate-Based Asynchronous Decomposition Technique for Realistic Security-Constrained Optimal Power Flow Problems

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0210 mathematical model, page 1 of 1](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A power dispatcher coordinates three generators for normal operation and one specified outage. Normal demand must be fully met. During the outage, the first generator is unavailable, the second keeps its normal output, and the third may adjust within its limited capacity. Any remaining shortfall is recorded as unserved demand. Normal dispatch therefore affects the support available during the outage. The dispatcher balances normal generation costs against the penalty for that shortfall, minimizing their combined cost.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Petra, Cosmin G.; Aravena, Ignacio. (2023). A Surrogate-Based Asynchronous Decomposition Technique for Realistic Security-Constrained Optimal Power Flow Problems. Operations Research, 71(6), 2015–2030. [DOI: 10.1287/opre.2022.0229](https://doi.org/10.1287/opre.2022.0229)

```bibtex
@article{P0210,
  author = {Petra, Cosmin G. and Aravena, Ignacio},
  title = {{A Surrogate-Based Asynchronous Decomposition Technique for Realistic Security-Constrained Optimal Power Flow Problems}},
  journal = {Operations Research},
  year = {2023},
  volume = {71},
  number = {6},
  pages = {2015--2030},
  doi = {10.1287/opre.2022.0229},
  url = {https://doi.org/10.1287/opre.2022.0229}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/opre.2022.0229) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/opre.2022.0229)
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

All units share one bus and one demand balance. The large instances vary the number of dispatchable units and consider the separate loss of each of the two larger scheduled units. Every base output can rise or fall while sharing the load, and the designated responder can cover either outage. The generator solves the full quadratic model using Gurobi. The `outage_dispatch` submission contains `base` generation and the `delta` and `shortage` vectors in input contingency order.
