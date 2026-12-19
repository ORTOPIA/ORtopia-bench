# Airline Itinerary Booking Acceptance

**English** · [简体中文](README.md#chinese)

**P0446** · Aviation, Railways and Maritime Ports

Cross-domain research: Finance and Business.

**Source paper:** An Analysis of Bid-Price Controls for Network Revenue Management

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

An airline receives booking requests for different itineraries before departure and decides whether to accept each request after observing its route and fare. An itinerary may consume seats on several flight legs, and group bookings may require multiple seats. All accepted bookings must fit the limited capacity of every leg. Request types and fares are uncertain, future requests are unknown, and cancellations, no-shows, and overbooking are excluded. The airline balances immediate fare revenue against retaining seats for later requests to maximize expected total booking revenue.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Talluri, Kalyan; van Ryzin, Garrett. (1998). An Analysis of Bid-Price Controls for Network Revenue Management. Management Science, 44(11-part-1), 1577–1593. [DOI: 10.1287/mnsc.44.11.1577](https://doi.org/10.1287/mnsc.44.11.1577)

```bibtex
@article{P0446,
  author = {Talluri, Kalyan and van Ryzin, Garrett},
  title = {{An Analysis of Bid-Price Controls for Network Revenue Management}},
  journal = {Management Science},
  year = {1998},
  volume = {44},
  number = {11-part-1},
  pages = {1577--1593},
  doi = {10.1287/mnsc.44.11.1577},
  url = {https://doi.org/10.1287/mnsc.44.11.1577}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/mnsc.44.11.1577) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/mnsc.44.11.1577) · [INFORMS publisher](https://pubsonline.informs.org/doi/abs/10.1287/mnsc.44.11.1577)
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

Small instances I001, I002 and I003 contain 124 × 124, 124 × 124, 124 × 124 variables × constraints, respectively.

The complete adapted stochastic control and exact Bellman characterization are retained. The numerical family uses integer capacities, mutually exclusive itinerary-arrival branches and continuous uniform fares, integrated exactly. A deterministic or bid-price approximation is not substituted for the control problem.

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

The three large cases have 1,000,000, 1,000,002 and 1,000,004 itineraries on one connected network each. Every itinerary uses two adjacent connecting legs. Even-numbered itineraries also use a common hub leg. Each leg has one seat for the two sales periods. An accepted first-period fare changes which itineraries can still be sold. Each itinerary has an independently adjustable first-period acceptance threshold. The first Gurobi QP loads 2,000,001 variables and 1,000,001 constraints. Exact backward induction independently verifies the optimum. The checker evaluates submitted thresholds against the fare distributions and remaining seats.

<!-- benchmark:standard-submission:start -->
## Standard submissions

Standard submission: all ten instances of this problem share [solution_template.json](solution_template.json) in the problem directory. In a copy, enter the SHA-256 of the selected instance file and your own decisions. Remove the top-level `template` marker and save as `my_solution.json`. The evaluator can use the local checker or `tools/check_added_problems.py`. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->
