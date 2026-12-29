# Single-Bus Generation Dispatch with Individual Generator Outages

**English** · [简体中文](README.zh-CN.md)

**P0210** · Energy and Infrastructure

**Source paper:** A Surrogate-Based Asynchronous Decomposition Technique for Realistic Security-Constrained Optimal Power Flow Problems

<!-- benchmark:scenario-summary:start -->
For a single period, schedule normal output for all generators connected to one bus and prepare a separate response for each listed single-generator outage. The nonempty outage list contains distinct generators and all outages have equal weight. A designated responding generator is outside that list.

Demand and generator capacities are given and nonnegative. Every output is continuous and lies between zero and the unit's capacity. Normal generation must meet demand exactly. In each outage the failed generator produces zero, the responder adds a signed continuous adjustment to its normal output and every other unit keeps its normal output. Generation plus nonnegative continuous shortage must meet the same demand. There are no additional independent bounds on adjustment or shortage.

Each generator's normal cost is its squared output times its quadratic coefficient plus its output times its linear coefficient. Use the same convention for shortages with common penalty coefficients. Quadratic coefficients are positive and linear coefficients are nonnegative. Apply all coefficients directly. There is no separate charge for outage generation or adjustment. Choose normal outputs, adjustments and shortages to minimize normal generation cost plus the arithmetic mean of shortage costs over outages.
<!-- benchmark:scenario-summary:end -->

[Statement](problem_description/without_symbols/problem_statement_plain.md) · [Symbolic statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Submission template](solution_template.json) · [Checker](solver_code/check_feasibility.py)

## Instances and submissions

| Tier | Case | Generators | Outages | Demand |
|---|---|---:|---:|---:|
| Small | I001 | 3 | 1 | 2.1956 |
| Medium | I001 | 10,000 | 2 | 207.39759254455566 |
| Large | H002 | 50,000 | 2,048 | 39,888.5625 |
| Real | P0210-ERCO-20250617-PEAK | 1,865 | 526 | 75,920 MW |

Submit `base` in generator order and `delta` and `shortage` in input outage order. IDs start at zero.

The empirical case uses [EIA-860M inventory](https://www.eia.gov/electricity/data/eia860m/archive/xls/june_generator2025.xlsx) and [EIA-930 hourly load](https://www.eia.gov/electricity/gridmonitor/sixMonthFiles/EIA930_BALANCE_2025_Jan_Jun.csv). We select operating ERCO generators excluding batteries with positive net summer capacity in June 2025 and take the daily peak for June 17. The capacity limit equals summer capacity. The largest natural gas combustion turbine responds. Each other generator of at least 100 MW is a separate outage. Costs, availability, outage selection and response rules are benchmark assumptions.

The [generator](generator.py) defaults to seed 189303402 for H002. For the real case supply the workbook as `eia-june-2025-generator-inventory.xlsx` and the gzipped CSV as `eia930-2025h1.csv.gz` in the directory passed with `--source`. The solver requires NumPy and Gurobi.

All four cases share a standalone solver. Pass it to `tools/evaluate_solution.py --solver` for an isolated replay.

```bash
python solver_code/solver.py --instance data_instances/large/H002/instance.json --output answer.json
python solver_code/check_feasibility.py --scale large --strict --solution answer.json
```

<!-- benchmark:compiled-math:start -->
## Mathematical model

[LaTeX](mathematical_model.tex)

![P0210 Mathematical model](assets/mathematical_model/page-01.svg)
<!-- benchmark:compiled-math:end -->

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
