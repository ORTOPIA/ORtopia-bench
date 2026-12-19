# Order Allocation and Busy-Time Pay for Crowdsourced Last-Mile Delivery

**English** · [简体中文](README.md#chinese)

**P0004** · Warehousing, Logistics and Supply Chains

Finance and Business. The platform also sets couriers’ hourly compensation for busy time.

**Source paper:** Crowdsourcing Last-Mile Deliveries

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0004 mathematical model, page 1 of 2](assets/mathematical_model_en/page-01.svg)

![P0004 mathematical model, page 2 of 2](assets/mathematical_model_en/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A delivery platform decides what share of orders to assign to crowdsourced drivers and how much to pay for their travel and service time. Driver numbers, batch sizes, and assignments are already fixed. Uncertain arrivals, service durations, and drivers' opportunity costs require capacity reserves, attractive compensation, and delivery guarantees that account for waiting accumulated across successive batches. The platform balances driver payments against third-party delivery charges to minimize a conservative upper estimate of cost per order.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Fatehi, Soraya; Wagner, Michael R. (2022). Crowdsourcing Last-Mile Deliveries. Manufacturing & Service Operations Management, 24(2), 791–809. [DOI: 10.1287/msom.2021.0973](https://doi.org/10.1287/msom.2021.0973)

```bibtex
@article{P0004,
  author = {Fatehi, Soraya and Wagner, Michael R.},
  title = {{Crowdsourcing Last-Mile Deliveries}},
  journal = {Manufacturing \& Service Operations Management},
  year = {2022},
  volume = {24},
  number = {2},
  pages = {791--809},
  doi = {10.1287/msom.2021.0973},
  url = {https://doi.org/10.1287/msom.2021.0973}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/msom.2021.0973) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/msom.2021.0973)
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

The two market-wide policy decisions in equation (14) are the crowdsourced share P and wage w. Each batch service expression G and each batch-history expression F has its own Gurobi column, linked by an equality to the same x=1/P and bounded above by the original deadline. The first case has 2,000 G columns, 999,000 F columns and two policy columns, for 1,001,002 columns before presolve. The submission stores P, w, all G values by batch, then F values by increasing lag and batch. Encode little-endian float64 values with zlib and Base64. The public checker also accepts a JSON object with just P and w and an optional objective_value. It reconstructs each service quantity from the instance, checks its deadline and evaluates the objective.

```bash
python generator.py --scale large --batch-service --size 1000 --seed 20260041 --time-limit 3600 --out generated/I001
```
