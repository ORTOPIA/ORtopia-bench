# Advance Flight Cancellation and Aircraft Recovery After Disruption

**English** · [简体中文](README.md#chinese)

**P0080** · Aviation, Railways and Maritime Ports

**Source paper:** Aircraft recovery with precancellation

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0080 mathematical model, page 1 of 1](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

An airline decides which flights to cancel before a disruption is revealed, then selects aircraft routes, delays, and further cancellations for the realized scenario. Recovery routes must respect aircraft availability, airport connections, turnaround times, slot capacities, and end-of-horizon base requirements. Advance cancellation is cheaper than cancellation during recovery, but cannot use information revealed later. The airline balances those advance decisions against expected reassignment, delay, later cancellation, and aircraft-shortage costs across the disruption scenarios.
<!-- benchmark:scenario-summary:end -->


One aircraft uses a common advance-cancellation plan across two connected flight banks. The cases contain 170,001, 170,002 and 170,003 scenarios. After identical operating conditions are merged by available windows, feasible routes and their costs, six nonempty dispatches remain possible in each distinct situation. This gives at least 1,016,640, 1,016,532 and 1,016,772 actual route choices, respectively.

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Su, Yi; Xie, Kexin; Huang, Lei; Zhang, Xiaoning; Chen, Chutian; Liang, Zhe. (2025). Aircraft recovery with precancellation. Transportation Research Part B: Methodological, 199, Article 103279. [DOI: 10.1016/j.trb.2025.103279](https://doi.org/10.1016/j.trb.2025.103279)

```bibtex
@article{P0080,
  author = {Su, Yi and Xie, Kexin and Huang, Lei and Zhang, Xiaoning and Chen, Chutian and Liang, Zhe},
  title = {{Aircraft recovery with precancellation}},
  journal = {Transportation Research Part B: Methodological},
  year = {2025},
  volume = {199},
  pages = {103279},
  doi = {10.1016/j.trb.2025.103279},
  url = {https://doi.org/10.1016/j.trb.2025.103279}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trb.2025.103279) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trb.2025.103279)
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
