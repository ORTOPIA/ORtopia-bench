# Fleet Loaded-Movement and Empty-Repositioning Decisions

**English** · [简体中文](README.md#chinese)

**P0449** · Warehousing, Logistics and Supply Chains

**Source paper:** Sensitivity Analysis of a Dynamic Fleet Management Model Using Approximate Dynamic Programming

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

A transport operator manages a fixed fleet of one vehicle type. Each period, it observes vehicle locations and current loads, then assigns vehicles to loaded trips, empty repositioning, or remaining at their location. Loaded movements cannot exceed observed loads; uncovered freight immediately goes to an emergency subcontractor. All vehicles must be assigned, and their destinations determine next period's fleet distribution. Without future load information, the operator minimizes current dispatch cost plus a supplied approximation of subsequent fleet costs, then records actual operating costs along the resulting sequence.
<!-- benchmark:scenario-summary:end -->


The three large cases have 1,000, 1,001 and 1,002 freight terminals, one initial vehicle per terminal, and four, five and six consecutive dispatch periods. Every ordered terminal pair supports empty and loaded movements. Arrival totals determine the continuation cost. A single full stage has 3,001,000, 3,007,004 and 3,013,014 variables, respectively, with 1,003,000, 1,005,004 and 1,007,010 constraints. Gurobi solves each stage after eliminating strictly dominated remote moves and unused continuation segments. The independent checker visits every freight lane, matches the feasible stage cost to a full-model dual bound and verifies the cumulative realized dispatch cost.

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Topaloglu, Huseyin; Powell, Warren B. (2007). Sensitivity Analysis of a Dynamic Fleet Management Model Using Approximate Dynamic Programming. Operations Research, 55(2), 319–331. [DOI: 10.1287/opre.1060.0347](https://doi.org/10.1287/opre.1060.0347)

```bibtex
@article{P0449,
  author = {Topaloglu, Huseyin and Powell, Warren B.},
  title = {{Sensitivity Analysis of a Dynamic Fleet Management Model Using Approximate Dynamic Programming}},
  journal = {Operations Research},
  year = {2007},
  volume = {55},
  number = {2},
  pages = {319--331},
  doi = {10.1287/opre.1060.0347},
  url = {https://doi.org/10.1287/opre.1060.0347}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/opre.1060.0347) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/opre.1060.0347) · [INFORMS publisher](https://pubsonline.informs.org/doi/abs/10.1287/opre.1060.0347)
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

Small instances I001, I002 and I003 contain 148 × 108, 148 × 108, 148 × 108 variables × constraints, respectively (each original freight-dispatch stage).

The selected model executes stage problems (11)–(17) under a supplied policy through recursion (18), without policy training or perfect-information horizon optimization. Each native stage objective includes continuation value; the reported trajectory cost sums actual dispatch costs only. Terminal approximation data must be explicit rather than silently replacing the source omission by zero.

The complete model above retains the source qualifications. Public inputs separate mathematical data from construction witnesses and generation-audit metadata. Reference results keep their actual solver status and objective. The checker recomputes model constraints and the submitted objective; it accepts other feasible solutions and does not certify global optimality from a status label.

**Source version:** The attached PDF is an author manuscript recording acceptance in February 2006. The reference on this page gives the 2007 publication.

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
