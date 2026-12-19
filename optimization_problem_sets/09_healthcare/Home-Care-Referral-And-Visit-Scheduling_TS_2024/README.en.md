# Home Care Referral Acceptance, Visit Scheduling, Diversion and Nurse Routing

**English** · [简体中文](README.md#chinese)

**P0452** · Healthcare

Cross-domain research: Warehousing, Logistics and Supply Chains.

**Source paper:** Dynamic Home Care Routing and Scheduling with Uncertain Number of Visits per Referral

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete selected LaTeX model is compiled below, preserving its original language, notation, objective, constraints and source qualifications. The vector pages can be enlarged. [LaTeX source](mathematical_model.tex).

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


The large cases use a state capacity parameter of 7. The complete D-ALP has 2,052,000 variables and 2,052,006 constraints. The solver first solves this LP, then computes the greedy daily decision. The published objective is from that second step.

`python generator.py --scale large --output-dir generated --seed 20260727`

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
| [paper.pdf](paper.pdf) | Source paper |
| [mathematical_model.tex](mathematical_model.tex) | Complete selected model and source qualifications |
| [generator.py](generator.py) | Standalone instance construction, solving and checking |
| [data_instances/README.en.md](data_instances/README.en.md) | Three small, four medium and three large instances, with results |
| [problem_description/with_symbols](problem_description/with_symbols) | Chinese and English symbolic descriptions |
| [problem_description/without_symbols](problem_description/without_symbols) | Chinese and English plain-language descriptions |
| [solver_code](solver_code) | Solver, mathematical checker and source manifest |

## Selected model and input scope

The full D-ALP is followed by daily greedy optimization using its optimal dual prices. This is an affine approximation to discounted infinite-horizon value, not an exact dynamic program. All scheduled-patient features and action constraints remain, with source qualifications on state weights, tuning endpoints and boundary indices disclosed.

The complete model above retains the source qualifications. Public inputs separate mathematical data from construction witnesses and generation-audit metadata. Reference results keep their actual solver status and objective. The checker recomputes model constraints and the submitted objective; it accepts other feasible solutions and does not certify global optimality from a status label.

**Source version:** The attached PDF is the March 12, 2024 preprint (arXiv:2403.11410v1, submitted March 18). The reference on this page identifies the corresponding published article.

## Generate, solve and check

Run these commands from this problem directory. Generation does not run an optimizer unless `--solve` is specified. Install the dependencies used by the bundled source; optimization with Gurobi requires `gurobipy` and a valid license.

If independent quality checks explicitly reject a batch, the generator changes the seed for the whole batch, with at most 8 attempts. The manifest records `requested_seed`, `effective_seed` and rejection reasons; use `--max-generation-attempts 1` to use only the supplied seed. Public inputs are written only after all selected instances pass validation.

Install the runtime dependencies for this batch with the following command. Gurobi optimization also requires a valid license.

```shell
python -m pip install gurobipy numpy mpmath
```

```shell
python generator.py --output-dir generated --scale all --seed 20261117
python generator.py --output-dir generated_solved --scale small --seed 20261117 --solve
python generator.py --check --instance data_instances/small/I001/instance.json --solution data_instances/small/I001/solution.json --output check_report.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution data_instances/small/I001/solution.json --output check_report.json
```

<!-- benchmark:standard-submission:start -->
## Standard submissions

Standard submission: all ten instances of this problem share [solution_template.json](solution_template.json) in the problem directory. In a copy, enter the SHA-256 of the selected instance file and your own decisions. Remove the top-level `template` marker and save as `my_solution.json`. The evaluator can use the local checker or `tools/check_added_problems.py`. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->
