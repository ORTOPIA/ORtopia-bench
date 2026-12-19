# Viewer Segment Advertising Allocation and Campaign Delivery Planning

**English** · [简体中文](README.md#chinese)

**P0454** · Finance and Business

**Source paper:** Integrated Ad Delivery Planning for Targeted Display Advertising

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

An online advertising publisher allocates each audience segment's impression opportunities between guaranteed contracts and spot-market campaigns during one planning period. Campaigns can use only their targeted segments, and total allocations cannot exceed each segment's available share. Guaranteed contracts require both impression delivery and expected reach measured as distinct people, while spot campaigns have individual budget limits. Segment supply is uncertain. Using the specified risk allowances and conservative reach approximation, the publisher seeks a higher conservative estimate of spot-market revenue while meeting adjusted delivery and reach requirements.
<!-- benchmark:scenario-summary:end -->


Eight thousand guaranteed and eight spot campaigns share 128 audience segments. The full ADP-2 model has 3,090,057 variables and 9,233,296 constraints. Gurobi uses the four, five or six distinct contract terms to solve an equivalent reduced LP. Submissions can assign each customer separately. The checker verifies impressions, robust reach and available inventory for every campaign and segment. Each case has at least 1,024,000 direct decision variables.

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Shen, Huaxiao; Li, Yanzhi; Chen, Youhua (Frank); Pan, Kai. (2021). Integrated Ad Delivery Planning for Targeted Display Advertising. Operations Research, 69(5), 1409–1429. [DOI: 10.1287/opre.2021.2136](https://doi.org/10.1287/opre.2021.2136)

```bibtex
@article{P0454,
  author = {Shen, Huaxiao and Li, Yanzhi and Chen, Youhua (Frank) and Pan, Kai},
  title = {{Integrated Ad Delivery Planning for Targeted Display Advertising}},
  journal = {Operations Research},
  year = {2021},
  volume = {69},
  number = {5},
  pages = {1409--1429},
  doi = {10.1287/opre.2021.2136},
  url = {https://doi.org/10.1287/opre.2021.2136}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/opre.2021.2136) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/opre.2021.2136) · [INFORMS publisher](https://pubsonline.informs.org/doi/10.1287/opre.2021.2136)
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

Small instances I001, I002 and I003 contain 190 × 396, 190 × 396, 190 × 396 variables × constraints, respectively.

The complete single-period ADP-2 LP (10)–(23) is retained. Delivery and robust piecewise-reach transformations have specific scopes, while revenue and reach constructions include lower-bound approximations; general exact equivalence to the original chance-constrained model is not claimed. Unavailable official companion material and the printed free-variable domains remain disclosed.

The complete model above retains the source qualifications. Public inputs separate mathematical data from construction witnesses and generation-audit metadata. Reference results keep their actual solver status and objective. The checker recomputes model constraints and the submitted objective; it accepts other feasible solutions and does not certify global optimality from a status label.

**Source version:** The attached PDF is explicitly labeled an accepted, pre-published manuscript. The reference on this page uses the journal publication information stated in that PDF.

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
