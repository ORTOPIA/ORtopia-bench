# Shared Automated Electric Vehicle Dispatch and Customer Assignment

**English** · [简体中文](README.md#chinese)

**P0451** · Public Transit and Shared Mobility

**Source paper:** A Real-Time Dispatching Strategy for Shared Automated Electric Vehicles with Performance Guarantees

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

A shared automated electric-vehicle operator chooses vehicle-to-customer-node assignments at a single decision time, using observed waiting times and a complete table of estimated dispatch durations. Each customer node represents a geographic zone and charge level; dispatch duration can include charging needed before pickup. Each vehicle can serve at most one node, and each node can receive at most one vehicle, while unmatched vehicles and nodes are allowed. The objective balances weighted dispatch duration against the benefit of serving customers who have waited longer.
<!-- benchmark:scenario-summary:end -->


The large cases have 500,000, 500,001 and 500,002 vehicles, with an equal number of waiting customers. All vehicles and customers share one dispatch epoch. A nonlocal dispatch costs more than its waiting benefit, so only three local matches per vehicle can be optimal. The Gurobi model has 3n binary variables and 2n constraints.

`python generator.py --scale large --output-dir generated --seed 20261117`

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Li, Li; Pantelidis, Theodoros; Chow, Joseph Y.J.; Jabari, Saif Eddin. (2021). A real-time dispatching strategy for shared automated electric vehicles with performance guarantees. Transportation Research Part E: Logistics and Transportation Review, 152, Article 102392. [DOI: 10.1016/j.tre.2021.102392](https://doi.org/10.1016/j.tre.2021.102392)

```bibtex
@article{P0451,
  author = {Li, Li and Pantelidis, Theodoros and Chow, Joseph Y.J. and Jabari, Saif Eddin},
  title = {{A real-time dispatching strategy for shared automated electric vehicles with performance guarantees}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2021},
  volume = {152},
  pages = {102392},
  doi = {10.1016/j.tre.2021.102392},
  url = {https://doi.org/10.1016/j.tre.2021.102392}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.tre.2021.102392) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.tre.2021.102392) · [www.sciencedirect.com](https://www.sciencedirect.com/science/article/pii/S1366554521001599)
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

Small instances I001, I002 and I003 contain 2,312 × 102, 2,312 × 102, 2,312 × 102 variables × constraints, respectively.

The complete one-epoch binary assignment problem (3)–(6) is retained. Charging and routing enter through supplied dispatch costs, without new battery scheduling, rebalancing or future-queue decisions. The gap between idle-vehicle graph prose and the printed all-node indices remains disclosed, without hidden forbidden-arc or empty-node zero fixing.

The complete model above retains the source qualifications. Public inputs separate mathematical data from construction witnesses and generation-audit metadata. Reference results keep their actual solver status and objective. The checker recomputes model constraints and the submitted objective; it accepts other feasible solutions and does not certify global optimality from a status label.

**Source version:** The attached PDF is accepted preprint arXiv:2006.15615v3 (June 8, 2021). The reference on this page identifies the corresponding published article.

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
