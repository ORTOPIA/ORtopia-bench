# Single-Flight Fare-Product Offering

**English** · [简体中文](README.md#chinese)

**P0447** · Aviation, Railways and Maritime Ports

Cross-domain research: Finance and Business.

**Source paper:** Revenue Management Under a General Discrete Choice Model of Consumer Behavior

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

An airline sells a limited number of seats on one flight leg using fare products with fixed prices. Depending on remaining seats and time until departure, it chooses which products to offer. Customers arrive randomly and may switch among available products or buy nothing, according to specified choice probabilities. Each purchase uses one seat, sales stop at capacity, and unused seats have no value after the booking period. The airline balances revenue from the current offer set against the future value of retained seats to maximize expected total revenue.
<!-- benchmark:scenario-summary:end -->


Each case has 540 seats and 2,160 sales periods. The airline chooses an assortment based on the remaining seats and selling time. Exact Bellman recursion computes the offer policy, and the checker replays its transitions and revenue at reachable states. Each case has at least 1,020,870 direct decision variables.

`python generator.py --scale large --output-dir generated --seed 20261117`

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Talluri, Kalyan; van Ryzin, Garrett. (2004). Revenue Management Under a General Discrete Choice Model of Consumer Behavior. Management Science, 50(1), 15–33. [DOI: 10.1287/mnsc.1030.0147](https://doi.org/10.1287/mnsc.1030.0147)

```bibtex
@article{P0447,
  author = {Talluri, Kalyan and van Ryzin, Garrett},
  title = {{Revenue Management Under a General Discrete Choice Model of Consumer Behavior}},
  journal = {Management Science},
  year = {2004},
  volume = {50},
  number = {1},
  pages = {15--33},
  doi = {10.1287/mnsc.1030.0147},
  url = {https://doi.org/10.1287/mnsc.1030.0147}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/mnsc.1030.0147) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/mnsc.1030.0147) · [INFORMS publisher](https://pubsonline.informs.org/doi/abs/10.1287/mnsc.1030.0147)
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

Small instances I001, I002 and I003 contain 172 × 190, 172 × 190, 172 × 190 variables × constraints, respectively.

The complete nondominated-set dynamic program uses general choice probabilities. Its offered sets are derived from all product subsets, without arbitrary pruning or assumed nesting. The source's unassigned zero-time/zero-inventory corner and the scope of its treatment remain disclosed; no extra positive-arrival-rate assumption is imposed.

The complete model above retains the source qualifications. Public inputs separate mathematical data from construction witnesses and generation-audit metadata. Reference results keep their actual solver status and objective. The checker recomputes model constraints and the submitted objective; it accepts other feasible solutions and does not certify global optimality from a status label.

**Source version:** The attached PDF is the October 21, 2001 author manuscript. The reference on this page gives the 2004 publication; the model remains based on the attached version.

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
