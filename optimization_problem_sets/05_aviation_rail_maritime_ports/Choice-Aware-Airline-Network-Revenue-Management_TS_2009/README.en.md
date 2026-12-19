# Airline Seat Valuation and Booking-Revenue Estimation

**English** · [简体中文](README.md#chinese)

**P0450** · Aviation, Railways and Maritime Ports

Cross-domain research: Finance and Business.

**Source paper:** An Approximate Dynamic Programming Approach to Network Revenue Management with Customer Choice

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete selected LaTeX model is compiled below, preserving its original language, notation, objective, constraints and source qualifications. The vector pages can be enlarged. [LaTeX source](mathematical_model.tex).

![Mathematical model, page 1 of 2 pages](assets/mathematical_model/page-01.svg)

![Mathematical model, page 2 of 2 pages](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

An airline estimates the revenue potential of its remaining seats by choosing a base revenue estimate and a value for each seat on each flight leg in every booking period. Given arrival and purchase probabilities describe how customers respond to offered itinerary and fare products. Across every remaining-capacity state and feasible offer set, the estimate must cover current expected fares and estimated future value, with no value after the booking horizon. The objective is to obtain the lowest initial revenue upper bound within this approximation.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Zhang, Dan; Adelman, Daniel. (2009). An Approximate Dynamic Programming Approach to Network Revenue Management with Customer Choice. Transportation Science, 43(3), 381–394. [DOI: 10.1287/trsc.1090.0262](https://doi.org/10.1287/trsc.1090.0262)

```bibtex
@article{P0450,
  author = {Zhang, Dan and Adelman, Daniel},
  title = {{An Approximate Dynamic Programming Approach to Network Revenue Management with Customer Choice}},
  journal = {Transportation Science},
  year = {2009},
  volume = {43},
  number = {3},
  pages = {381--394},
  doi = {10.1287/trsc.1090.0262},
  url = {https://doi.org/10.1287/trsc.1090.0262}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/trsc.1090.0262) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/trsc.1090.0262) · [INFORMS publisher](https://pubsonline.informs.org/doi/abs/10.1287/trsc.1090.0262)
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

Small instances I001, I002 and I003 contain 102 × 1,394, 105 × 1,435, 108 × 1,476 variables × constraints, respectively.

The selected printed D1 contains objective (6), the complete inequality family (7) and fixed terminal coefficients. It optimizes affine coefficients and approximates the original dynamic program rather than exactly reformulating it. Dual P1, experimental monotonicity constraints and unavailable appendix conditions are not imported.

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

Large inputs use one seat over about 500,000 selling periods. Offering both products changes the purchase probabilities from their single-product values. The full native D1 contains every available state-assortment inequality. The published solution stores both affine coefficients for each period.

<!-- benchmark:standard-submission:start -->
## Standard submissions

Standard submission: all ten instances of this problem share [solution_template.json](solution_template.json) in the problem directory. In a copy, enter the SHA-256 of the selected instance file and your own decisions. Remove the top-level `template` marker and save as `my_solution.json`. The evaluator can use the local checker or `tools/check_added_problems.py`. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->
