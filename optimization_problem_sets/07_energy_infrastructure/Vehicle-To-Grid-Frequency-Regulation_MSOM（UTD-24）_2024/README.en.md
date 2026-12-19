# Vehicle Batteries Providing Reliable Frequency Regulation

**English** · [简体中文](README.md#chinese)

**P0035** · Energy and Infrastructure

Finance and Business. Choose regulation-market bid capacity jointly with baseline charging power.

**Source paper:** Reliable Frequency Regulation Through Vehicle-to-Grid: Encoding Legislation with Robust Constraints

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0035 mathematical model, page 1 of 3](assets/mathematical_model_en/page-01.svg)

![P0035 mathematical model, page 2 of 3](assets/mathematical_model_en/page-02.svg)

![P0035 mathematical model, page 3 of 3](assets/mathematical_model_en/page-03.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A vehicle-battery operator schedules baseline charging and offers frequency-regulation capacity during a fixed operating window. Driving consumes energy, regulation calls are uncertain, and charging efficiency and power limits affect available storage. The plan must keep battery levels within their limits under the specified uncertainty windows while also considering a desired end-of-window charge level. Using time-dependent prices and the supplied billing rules, the operator seeks to minimize operating charges and the cost of departing from that terminal target while providing reliable regulation service.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Lauinger, Dirk; Vuille, François; Kuhn, Daniel. (2024). Reliable Frequency Regulation Through Vehicle-to-Grid: Encoding Legislation with Robust Constraints. Manufacturing & Service Operations Management, 26(2), 722–738. [DOI: 10.1287/msom.2022.0154](https://doi.org/10.1287/msom.2022.0154)

```bibtex
@article{P0035,
  author = {Lauinger, Dirk and Vuille, Fran{\c{c}}ois and Kuhn, Daniel},
  title = {{Reliable Frequency Regulation Through Vehicle-to-Grid: Encoding Legislation with Robust Constraints}},
  journal = {Manufacturing \& Service Operations Management},
  year = {2024},
  volume = {26},
  number = {2},
  pages = {722--738},
  doi = {10.1287/msom.2022.0154},
  url = {https://doi.org/10.1287/msom.2022.0154}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/msom.2022.0154) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/msom.2022.0154)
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

The three large instances follow one vehicle through 500,001, 500,002 and 500,003 consecutive five-minute bidding intervals, approximately 4.75 years each. This synthetic long-horizon stress case retains the source battery, efficiencies, driving demand and power ranges. Each interval has a baseline charging decision, a reserve offer and separately sampled tariffs. The same battery carries energy across all dates. Use `--bid-calendar --periods` to select the calendar and its number of bids.


<!-- benchmark:standard-submission:start -->
Standard submission: all ten instances of this problem share [solution_template.json](solution_template.json) in the problem directory. In a copy, enter the SHA-256 of the selected instance file and your own decisions. Remove the top-level `template` marker and save as `my_solution.json`. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->
