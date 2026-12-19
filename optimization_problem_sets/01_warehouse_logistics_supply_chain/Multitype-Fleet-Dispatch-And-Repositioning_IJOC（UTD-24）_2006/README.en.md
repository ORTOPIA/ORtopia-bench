# Fleet Vehicle Assignment and Empty Repositioning

**English** · [简体中文](README.md#chinese)

**P0444** · Warehousing, Logistics and Supply Chains

**Source paper:** Dynamic-Programming Approximations for Stochastic Time-Staged Integer Multicommodity-Flow Problems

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

A transport operator manages several reusable vehicle types. Each period, it observes current freight demand and vehicle arrivals, then assigns available vehicles to loaded trips or empty repositioning. Loaded assignments cannot exceed observed demand; freight not handled by the owned fleet goes to external carriers. Vehicles remain unavailable until their specified travel times elapse, and vehicle counts must carry consistently between periods. Using current information, the operator chooses a state-dependent dispatch policy to maximize expected incremental profit relative to outsourcing, after accounting for empty-movement costs over the planning horizon.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Topaloglu, Huseyin; Powell, Warren B. (2006). Dynamic-Programming Approximations for Stochastic Time-Staged Integer Multicommodity-Flow Problems. INFORMS Journal on Computing, 18(1), 31–42. [DOI: 10.1287/ijoc.1040.0079](https://doi.org/10.1287/ijoc.1040.0079)

```bibtex
@article{P0444,
  author = {Topaloglu, Huseyin and Powell, Warren B.},
  title = {{Dynamic-Programming Approximations for Stochastic Time-Staged Integer Multicommodity-Flow Problems}},
  journal = {INFORMS Journal on Computing},
  year = {2006},
  volume = {18},
  number = {1},
  pages = {31--42},
  doi = {10.1287/ijoc.1040.0079},
  url = {https://doi.org/10.1287/ijoc.1040.0079}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/ijoc.1040.0079) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/ijoc.1040.0079) · [INFORMS publisher](https://pubsonline.informs.org/doi/10.1287/ijoc.1040.0079)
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

Customer classes, multiperiod travel and the complete state-dependent Markov policy are retained. Numerical inputs use a finite joint demand law, positive integer travel times and physically realizable inbound resources; the full history expansion does not replace expectations by samples. Source horizon and terminal-notation limitations remain separate from the selected policy model.

The complete model above retains the source qualifications. Public inputs separate mathematical data from construction witnesses and generation-audit metadata. Reference results keep their actual solver status and objective. The checker recomputes model constraints and the submitted objective; it accepts other feasible solutions and does not certify global optimality from a status label.

**Source version:** The attached PDF is an author manuscript whose title page records a February 2004 revision. The reference on this page gives the 2006 publication; its title hyphenation differs slightly from the manuscript.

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

Two vehicle types serve two locations over two periods. The cases have 125,000, 125,001 and 125,002 customer classes. The solver assigns vehicles to individual customers at positive-demand observations and verifies the shared fleet’s revenue bound. The direct decision counts for I001, I002 and I003 are at least 1,000,000, 1,000,008 and 1,000,016, respectively.

<!-- benchmark:standard-submission:start -->
## Standard submissions

Standard submission: all ten instances of this problem share [solution_template.json](solution_template.json) in the problem directory. In a copy, enter the SHA-256 of the selected instance file and your own decisions. Remove the top-level `template` marker and save as `my_solution.json`. The evaluator can use the local checker or `tools/check_added_problems.py`. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->
