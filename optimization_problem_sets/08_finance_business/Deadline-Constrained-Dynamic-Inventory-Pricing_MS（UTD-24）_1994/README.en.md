# Inventory Sales Pricing

**English** · [简体中文](README.md#chinese)

**P0445** · Finance and Business

**Source paper:** Optimal Dynamic Pricing of Inventories with Stochastic Demand over Finite Horizons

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

A firm sells a fixed inventory before a deadline, adjusting prices in response to observed sales and optionally shutting demand off. Customer purchases arrive randomly at a rate that depends on price. Each sale reduces stock, replenishment is unavailable, and sales must stop when inventory runs out. Unsold units have no value at the deadline. The firm uses only information already observed to balance current revenue per unit, the pace of sales, and future opportunities for remaining stock, maximizing expected total revenue over the selling period.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Gallego, Guillermo; van Ryzin, Garrett. (1994). Optimal Dynamic Pricing of Inventories with Stochastic Demand over Finite Horizons. Management Science, 40(8), 999–1020. [DOI: 10.1287/mnsc.40.8.999](https://doi.org/10.1287/mnsc.40.8.999)

```bibtex
@article{P0445,
  author = {Gallego, Guillermo and van Ryzin, Garrett},
  title = {{Optimal Dynamic Pricing of Inventories with Stochastic Demand over Finite Horizons}},
  journal = {Management Science},
  year = {1994},
  volume = {40},
  number = {8},
  pages = {999--1020},
  doi = {10.1287/mnsc.40.8.999},
  url = {https://doi.org/10.1287/mnsc.40.8.999}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/mnsc.40.8.999) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/mnsc.40.8.999) · [INFORMS publisher](https://pubsonline.informs.org/doi/10.1287/mnsc.40.8.999)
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

Small instances I001, I002 and I003 contain 103 × 100, 105 × 102, 107 × 104 variables × constraints, respectively.

The complete continuous-time non-anticipating pricing problem and its Hamilton–Jacobi value characterization are retained. Numerical evaluation uses the disclosed exponential-demand family without relabeling the general source model as exponential. A property of optimal intensities is not imposed as a restriction on every admissible policy.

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

The large inputs start with 1,000,000, 1,001,000 and 1,002,000 units of one inventory. They retain the continuous-time exponential demand law and the R3 inventory recurrence. Each term and partial sum is normalized at the full sales horizon to keep coefficients representable. The checker verifies the full recurrence, objective and recovered continuous pricing policy.

<!-- benchmark:standard-submission:start -->
## Standard submissions

Standard submission: all ten instances of this problem share [solution_template.json](solution_template.json) in the problem directory. In a copy, enter the SHA-256 of the selected instance file and your own decisions. Remove the top-level `template` marker and save as `my_solution.json`. The evaluator can use the local checker or `tools/check_added_problems.py`. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->
