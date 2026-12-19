# Resource Allocation and Period Action Planning

**English** · [简体中文](README.md#chinese)

**P0453** · General Optimization and Network Modeling

**Source paper:** Online Stochastic Optimization with Wasserstein-Based Non-stationarity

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

A resource planner jointly selects actions for a finite sequence of periods while coordinating several shared resource budgets. The complete realized sequence of environmental conditions is given, so each action's reward and resource use are determined by those conditions. Every period must use the same allowed action set, and each resource's cumulative consumption must remain within its initial budget. Actions that consume no resources are available. The objective maximizes total realized reward across all periods, providing a full-information benchmark for sequential operations.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Jiang, Jiashuo; Li, Xiaocheng; Zhang, Jiawei. (2025). Online Stochastic Optimization with Wasserstein-Based Nonstationarity. Management Science, 71(11), 9104–9122. [DOI: 10.1287/mnsc.2020.03850](https://doi.org/10.1287/mnsc.2020.03850)

```bibtex
@article{P0453,
  author = {Jiang, Jiashuo and Li, Xiaocheng and Zhang, Jiawei},
  title = {{Online Stochastic Optimization with Wasserstein-Based Nonstationarity}},
  journal = {Management Science},
  year = {2025},
  volume = {71},
  number = {11},
  pages = {9104--9122},
  doi = {10.1287/mnsc.2020.03850},
  url = {https://doi.org/10.1287/mnsc.2020.03850}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/mnsc.2020.03850) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/mnsc.2020.03850) · [INFORMS publisher](https://pubsonline.informs.org/doi/abs/10.1287/mnsc.2020.03850)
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

Small instances I001, I002 and I003 contain 100 × 202, 100 × 202, 100 × 202 variables × constraints, respectively.

The selected model is the complete realized-data PCP offline benchmark over a common compact convex action set. Function and budget conditions are retained; online information restrictions, regret bounds, expectation relaxations and algorithm updates add no constraints here. Zero reward at the zero action is not imposed merely because a later proof invokes it.

The complete model above retains the source qualifications. Public inputs separate mathematical data from construction witnesses and generation-audit metadata. Reference results keep their actual solver status and objective. The checker recomputes model constraints and the submitted objective; it accepts other feasible solutions and does not certify global optimality from a status label.

**Source version:** The attached PDF is an author manuscript whose title uses “Non-stationarity.” The reference on this page identifies the 2025 publication, titled with “Nonstationarity.” The model remains based on the attached manuscript and is not replaced by this bibliographic addition.

## Generate, solve and check

Run these commands from this problem directory. Generation does not run an optimizer unless `--solve` is specified. Install the dependencies used by the bundled source; optimization with Gurobi requires `gurobipy` and a valid license.

If independent quality checks explicitly reject a batch, the generator changes the seed for the whole batch, with at most 8 attempts. The manifest records `requested_seed`, `effective_seed` and rejection reasons; use `--max-generation-attempts 1` to use only the supplied seed. Public inputs are written only after all selected instances pass validation.

Install the runtime dependencies for this batch with the following command. Gurobi optimization also requires a valid license.

```shell
python -m pip install gurobipy numpy mpmath scipy
```

```shell
python generator.py --output-dir generated --scale all --seed 20261117
python generator.py --output-dir generated_solved --scale small --seed 20261117 --solve
python generator.py --check --instance data_instances/small/I001/instance.json --solution data_instances/small/I001/solution.json --output check_report.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution data_instances/small/I001/solution.json --output check_report.json
```

Large instances have two decisions and four action-domain rows per period and share two budgets over the entire horizon. The default solver groups identical observations. Add --full-matrix to --solve to optimize the original per-period QCP. Large solves use Gurobi, NumPy and SciPy.

<!-- benchmark:standard-submission:start -->
## Standard submissions

Standard submission: all ten instances of this problem share [solution_template.json](solution_template.json) in the problem directory. In a copy, enter the SHA-256 of the selected instance file and your own decisions. Remove the top-level `template` marker and save as `my_solution.json`. The evaluator can use the local checker or `tools/check_added_problems.py`. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->
