# Intermodal Freight Vehicle Assignment, Service Frequency, Pricing, and Cargo Allocation

**English** · [简体中文](README.md#chinese)

**P0443** · Warehousing, Logistics and Supply Chains

Cross-domain research: Finance and Business.

**Source paper:** A choice-driven service network design and pricing including heterogeneous behaviors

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

An intermodal freight operator chooses vehicle assignments, service frequencies, origin-to-destination prices, and freight allocations. Shippers' specified preferences for prices and frequency determine choices between the operator's services and competing alternatives, with all demand allocated across those options. Decisions must respect fleet availability, operating time, frequency limits, capacity on each service leg, and compatible freight paths. Using the given choice and revenue evaluation rules, the operator balances freight revenue against service operating and freight transportation costs to improve the assessed net return.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Nicolet, Adrien; Atasoy, Bilge. (2024). A choice-driven service network design and pricing including heterogeneous behaviors. Transportation Research Part E: Logistics and Transportation Review, 191, Article 103740. [DOI: 10.1016/j.tre.2024.103740](https://doi.org/10.1016/j.tre.2024.103740)

```bibtex
@article{P0443,
  author = {Nicolet, Adrien and Atasoy, Bilge},
  title = {{A choice-driven service network design and pricing including heterogeneous behaviors}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2024},
  volume = {191},
  pages = {103740},
  doi = {10.1016/j.tre.2024.103740},
  url = {https://doi.org/10.1016/j.tre.2024.103740}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.tre.2024.103740) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.tre.2024.103740) · [www.sciencedirect.com](https://www.sciencedirect.com/science/article/pii/S1366554524003314)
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

The selected model is the final deterministic CD-SNDP MILP, including the per-service/type frequency cap (56), with fixed competitor utilities. The selected nonnegative-integer and frequency-bit interpretations are explicit. No general big-M bound absent from the source is claimed; the supplied finite coefficients are checked as given.

The complete model above retains the source qualifications. Public inputs separate mathematical data from construction witnesses and generation-audit metadata. Reference results keep their actual solver status and objective. The checker recomputes model constraints and the submitted objective; it accepts other feasible solutions and does not certify global optimality from a status label.

**Source version:** The attached PDF is preprint arXiv:2311.15907v1 (November 27, 2023). The reference on this page identifies the corresponding 2024 publication; the model remains based on the attached version.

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

A circular service calls at 1,001, 1,002 and 1,003 ports. The carrier posts a separate fare for every ordered pair of distinct ports. Shipments compete for capacity on each shared leg. The solver bounds profit across service frequencies and checks the fares and cargo allocations for every market. The direct decision counts for I001, I002 and I003 are at least 1,001,000, 1,003,002 and 1,005,006, respectively.

<!-- benchmark:standard-submission:start -->
## Standard submissions

Standard submission: all ten instances of this problem share [solution_template.json](solution_template.json) in the problem directory. In a copy, enter the SHA-256 of the selected instance file and your own decisions. Remove the top-level `template` marker and save as `my_solution.json`. The evaluator can use the local checker or `tools/check_added_problems.py`. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->
