# Generation and forward trading for an electricity producer

**English** · [简体中文](README.md#chinese)

**P0169** · Finance and Business

Energy and Infrastructure. Schedule generator operation and output alongside forward trading.

**Source paper:** A Stochastic Programming Approach to Power Portfolio Optimization

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0169 mathematical model, page 1 of 4](assets/mathematical_model/page-01.svg)

![P0169 mathematical model, page 2 of 4](assets/mathematical_model/page-02.svg)

![P0169 mathematical model, page 3 of 4](assets/mathematical_model/page-03.svg)

![P0169 mathematical model, page 4 of 4](assets/mathematical_model/page-04.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

An electricity company supplies regulated customers while coordinating its generators, forward and spot electricity trades, and natural-gas purchases under given operating conditions. Planning spans multiple periods and peak or off-peak products. Fuel and electricity balances, generator availability, operating requirements, trading positions, and liquidity limits must hold. The company must also meet periodic profit thresholds and limit losses on specified dates. It seeks to increase total operating profit through an integrated generation, trading, and fuel plan.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Sen, Suvrajeet; Yu, Lihua; Genc, Talat. (2006). A Stochastic Programming Approach to Power Portfolio Optimization. Operations Research, 54(1), 55–72. [DOI: 10.1287/opre.1050.0264](https://doi.org/10.1287/opre.1050.0264)

```bibtex
@article{P0169,
  author = {Sen, Suvrajeet and Yu, Lihua and Genc, Talat},
  title = {{A Stochastic Programming Approach to Power Portfolio Optimization}},
  journal = {Operations Research},
  year = {2006},
  volume = {54},
  number = {1},
  pages = {55--72},
  doi = {10.1287/opre.1050.0264},
  url = {https://doi.org/10.1287/opre.1050.0264}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/opre.1050.0264) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/opre.1050.0264)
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
