# Home Care Referral Acceptance, Visit Scheduling, Diversion and Nurse Routing

**English** · [简体中文](README.zh-CN.md)

**P0452** · Healthcare

Cross-domain research: Warehousing, Logistics and Supply Chains.

**Source paper:** Dynamic Home Care Routing and Scheduling with Uncertain Number of Visits per Referral

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

[LaTeX source](mathematical_model.tex).

![Mathematical model, page 1 of 5 pages](assets/mathematical_model/page-01.svg)

![Mathematical model, page 2 of 5 pages](assets/mathematical_model/page-02.svg)

![Mathematical model, page 3 of 5 pages](assets/mathematical_model/page-03.svg)

![Mathematical model, page 4 of 5 pages](assets/mathematical_model/page-04.svg)

![Mathematical model, page 5 of 5 pages](assets/mathematical_model/page-05.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A home-care provider decides which new referrals to accept, schedules first visits, and plans a single regular nurse's daily visits, diversions to on-call nurses, and overtime. Referrals and total visit requirements are uncertain; the need for another visit becomes known during the current visit. Accepted patients remain in care until discharge, with prescribed follow-up intervals. The provider first calibrates approximate long-term costs, then selects daily arrangements under first-visit deadlines and specified travel and working-time requirements, balancing rejection, diversion, travel, and overtime costs against estimated future care obligations.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Khorasanian, Danial; Patrick, Jonathan; Sauré, Antoine. (2024). Dynamic Home Care Routing and Scheduling with Uncertain Number of Visits per Referral. Transportation Science, 58(4), 841–859. [DOI: 10.1287/trsc.2023.0120](https://doi.org/10.1287/trsc.2023.0120)

```bibtex
@article{P0452,
  author = {Khorasanian, Danial and Patrick, Jonathan and Saur{\'{e}}, Antoine},
  title = {{Dynamic Home Care Routing and Scheduling with Uncertain Number of Visits per Referral}},
  journal = {Transportation Science},
  year = {2024},
  volume = {58},
  number = {4},
  pages = {841--859},
  doi = {10.1287/trsc.2023.0120},
  url = {https://doi.org/10.1287/trsc.2023.0120}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/trsc.2023.0120) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/trsc.2023.0120) · [INFORMS publisher](https://pubsonline.informs.org/doi/10.1287/trsc.2023.0120)
<!-- benchmark:paper-citation:end -->


| File or directory | Contents |
| --- | --- |
| [mathematical_model.tex](mathematical_model.tex) | Mathematical model |
| [generator.py](generator.py) | Instance generator |
| [data_instances](data_instances) | Input files by tier |
| [problem_description/with_symbols](problem_description/with_symbols) | Chinese and English symbolic descriptions |
| [problem_description/without_symbols](problem_description/without_symbols) | Chinese and English plain-language descriptions |
| [solver_code](solver_code) | Solver and mathematical checker |

## Decisions by tier

Calibrate the continuation value using the instance relevance coefficients. In the given state, minimize immediate cost plus discounted expected continuation cost over referral acceptance, visit schedules, diversions and routes.

[Symbolic statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Model details](problem_description/model_details.md)

**Source version:** The attached PDF is the March 12, 2024 preprint (arXiv:2403.11410v1, submitted March 18). The reference on this page identifies the corresponding published article.

## Generate, solve and check

Run these commands from the problem directory. The example solves small I001 and checks its decisions. Solving requires a valid Gurobi license.

```shell
python -m pip install gurobipy numpy mpmath
python solver_code/solver.py --instance data_instances/small/I001/instance.json --time-limit 3600 --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

To generate a separate input, keep the repository’s `tools/generators/` directory and run `python generator.py --scale small --seed 42 --out new_inputs`.

<!-- benchmark:standard-submission:start -->
## Submission format

Use the [solution template](solution_template.json) with the identifiers and dimensions of the selected instance.
<!-- benchmark:standard-submission:end -->
