# Dynamic Valuation of Limited Resources and Revenue Allocation to Customer Requests

**English** · [简体中文](README.md#chinese)

**P0448** · Finance and Business

**Source paper:** Dynamic Bid Prices in Revenue Management

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete selected LaTeX model is compiled below, preserving its original language, notation, objective, constraints and source qualifications. The vector pages can be enlarged. [LaTeX source](mathematical_model.tex).

![Mathematical model, page 1 of 3 pages](assets/mathematical_model/page-01.svg)

![Mathematical model, page 2 of 3 pages](assets/mathematical_model/page-02.svg)

![Mathematical model, page 3 of 3 pages](assets/mathematical_model/page-03.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A revenue manager evaluates limited resources serving customer classes that arrive randomly over a finite selling horizon. One decision assigns probability shares to resource states and feasible acceptance plans, maximizing approximate revenue while balancing expected resource quantities between periods. A separate decision estimates a base value and a value per resource unit in each period. These estimates must cover current revenue and subsequent resource value, while minimizing the initial valuation. Both evaluations use capacity-feasible acceptance plans and zero value after sales end to assess the resources' revenue potential.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Adelman, Daniel. (2007). Dynamic Bid Prices in Revenue Management. Operations Research, 55(4), 647–661. [DOI: 10.1287/opre.1060.0368](https://doi.org/10.1287/opre.1060.0368)

```bibtex
@article{P0448,
  author = {Adelman, Daniel},
  title = {{Dynamic Bid Prices in Revenue Management}},
  journal = {Operations Research},
  year = {2007},
  volume = {55},
  number = {4},
  pages = {647--661},
  doi = {10.1287/opre.1060.0368},
  url = {https://doi.org/10.1287/opre.1060.0368}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/opre.1060.0368) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/opre.1060.0368) · [INFORMS publisher](https://pubsonline.informs.org/doi/abs/10.1287/opre.1060.0368)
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

Small instances I001, I002 and I003 contain 1,361 × 102, 1,402 × 105, 1,443 × 108 variables × constraints, respectively (complete booking-capacity model).

The complete normalized P1 and paired D1 are separate linear programs, with their own objectives and constraints checked. Their primal–dual relationship does not make the affine value approximation identical to the original dynamic program. Experimental monotonicity or additional bid-price sign restrictions are not added.

The complete model above retains the source qualifications. Public inputs separate mathematical data from construction witnesses and generation-audit metadata. Reference results keep their actual solver status and objective. The checker recomputes model constraints and the submitted objective; it accepts other feasible solutions and does not certify global optimality from a status label.

**Source version:** The attached PDF is the published journal article.

## Generate, solve and check

Run these commands from this problem directory. Generation does not run an optimizer unless `--solve` is specified. Install the dependencies used by the bundled source; optimization with Gurobi requires `gurobipy` and a valid license.

If independent quality checks explicitly reject a batch, the generator changes the seed for the whole batch, with at most 8 attempts. The manifest records `requested_seed`, `effective_seed` and rejection reasons; use `--max-generation-attempts 1` to use only the supplied seed. Public inputs are written only after all selected instances pass validation.

Install the runtime dependencies for this batch with the following command. Gurobi optimization also requires a valid license.

```shell
python -m pip install gurobipy numpy scipy mpmath
```

```shell
python generator.py --output-dir generated --scale all --seed 20261117
python generator.py --output-dir generated_solved --scale small --seed 20261117 --solve
python generator.py --check --instance data_instances/small/I001/instance.json --solution data_instances/small/I001/solution.json --output check_report.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution data_instances/small/I001/solution.json --output check_report.json
```

Large inputs have about 500,000 booking periods and two fare classes competing for the same unit of inventory. The full P1 and D1 are solved under one 3600-second budget. The checker reconstructs state-action occupancy and checks every dual offer inequality.

<!-- benchmark:standard-submission:start -->
## Standard submissions

Standard submission: all ten instances of this problem share [solution_template.json](solution_template.json) in the problem directory. In a copy, enter the SHA-256 of the selected instance file and your own decisions. Remove the top-level `template` marker and save as `my_solution.json`. The evaluator can use the local checker or `tools/check_added_problems.py`. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->
