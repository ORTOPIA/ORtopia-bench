# Robust Portfolio Selection from Paired Historical Information

**English** · [简体中文](README.md#chinese)

**P0074** · Finance and Business

**Source paper:** Robustifying Conditional Portfolio Decisions via Optimal Transport

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0074 mathematical model, page 1 of 1](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

An investment manager uses current market information and paired historical observations of market conditions and asset returns to choose a suitable portfolio. Allowable ranges for allocations and the auxiliary return assessment are specified in advance. The assessment accounts for differences between present conditions and past observations, together with the required tradeoff involving returns. Within these investment requirements, the manager seeks an allocation with a low risk assessment that remains robust to the allowed shifts in historical data.
<!-- benchmark:scenario-summary:end -->

[Recomputation record for large instance I012](validation/2026-11-19-p0074-i012.md)

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Nguyen, Viet Anh; Zhang, Fan; Wang, Shanshan; Blanchet, José; Delage, Erick; Ye, Yinyu. (2025). Robustifying Conditional Portfolio Decisions via Optimal Transport. Operations Research, 73(5), 2801–2829. [DOI: 10.1287/opre.2021.0243](https://doi.org/10.1287/opre.2021.0243)

```bibtex
@article{P0074,
  author = {Nguyen, Viet Anh and Zhang, Fan and Wang, Shanshan and Blanchet, Jos{\'{e}} and Delage, Erick and Ye, Yinyu},
  title = {{Robustifying Conditional Portfolio Decisions via Optimal Transport}},
  journal = {Operations Research},
  year = {2025},
  volume = {73},
  number = {5},
  pages = {2801--2829},
  doi = {10.1287/opre.2021.0243},
  url = {https://doi.org/10.1287/opre.2021.0243}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/opre.2021.0243) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/opre.2021.0243)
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

The three large instances contain 1,000,000, 1,000,001 and 1,000,002 tradable securities, respectively, plus one prohibited security each. Every security has a distinct identifier and eight observed returns, and all securities share one investment budget. Each tradable security has a nonnegative portfolio weight that rules out short selling. Use `--size` for the number of paired market observations and `--assets` for the total number of securities, including the prohibited security.


<!-- benchmark:standard-submission:start -->
Standard submission: all ten instances of this problem share [solution_template.json](solution_template.json) in the problem directory. In a copy, enter the SHA-256 of the selected instance file and your own decisions. Remove the top-level `template` marker and save as `my_solution.json`. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->
