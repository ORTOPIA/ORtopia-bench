# Choosing Pickup-and-Delivery Routes with Time-Varying Travel Speeds

**English** · [简体中文](README.md#chinese)

**P0415** · Warehousing, Logistics and Supply Chains

**Source paper:** The time-dependent pickup and delivery problem with time windows

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0415 mathematical model, page 1 of 2](assets/mathematical_model_en/page-01.svg)

![P0415 mathematical model, page 2 of 2](assets/mathematical_model_en/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A transport operator chooses which pickup-and-delivery requests to accept and how to route a limited fleet. Accepted requests must be collected before delivery by the same vehicle, with payload capacity and service time windows respected. Road speeds vary over time, so travel crossing several speed periods is accumulated continuously; service and waiting also consume operating time. The objective maximizes accepted-request revenue after vehicle activation and total journey-time costs, allowing requests to be declined when they do not fit a profitable feasible plan.
<!-- benchmark:scenario-summary:end -->

The large cases contain two pickup appointment windows competing for five vehicles. Each compressed request row contains the pickup and delivery positions, load and fare; distances are absolute position differences. The generator evaluates FIFO travel under all seven speed intervals for every feasible singleton and pair and solves the resulting Gurobi route master. The checker replays all events of the submitted routes using the original time-dependent travel equations. Large cases require NumPy and gurobipy.

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Sun, Peng; Veelenturf, Lucas P.; Hewitt, Mike; Van Woensel, Tom. (2018). The time-dependent pickup and delivery problem with time windows. Transportation Research Part B: Methodological, 116, 1–24. [DOI: 10.1016/j.trb.2018.07.002](https://doi.org/10.1016/j.trb.2018.07.002)

```bibtex
@article{P0415,
  author = {Sun, Peng and Veelenturf, Lucas P. and Hewitt, Mike and Van Woensel, Tom},
  title = {{The time-dependent pickup and delivery problem with time windows}},
  journal = {Transportation Research Part B: Methodological},
  year = {2018},
  volume = {116},
  pages = {1--24},
  doi = {10.1016/j.trb.2018.07.002},
  url = {https://doi.org/10.1016/j.trb.2018.07.002}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trb.2018.07.002) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trb.2018.07.002)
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
