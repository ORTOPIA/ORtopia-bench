# Product Purchase Subsidy, Pricing, and Distribution

**English** · [简体中文](README.md#chinese)

**P0441** · Finance and Business

Cross-domain research: Warehousing, Logistics and Supply Chains.

**Source paper:** The Effects of Subsidies on Increasing Consumption through For-Profit and Not-For-Profit Newsvendors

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

A sponsor seeks to increase actual consumption with a limited subsidy budget. It first sets a subsidy per unit purchased for distribution, after which a profit-seeking firm chooses its selling price and market supply. Demand is uncertain and depends on price. The firm receives the subsidy on every unit supplied, including unsold units, and maximizes its expected profit within the allowed price range. Anticipating the firm's pricing and stocking response, the sponsor chooses the subsidy to maximize expected sales while keeping payments on total supply within its budget.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Berenguer, Gemma; Feng, Qi; Shanthikumar, Jeyaveerasingam George; Xu, Lei. (2017). The Effects of Subsidies on Increasing Consumption through For‐Profit and Not‐For‐Profit Newsvendors. Production and Operations Management, 26(6), 1191–1206. [DOI: 10.1111/poms.12632](https://doi.org/10.1111/poms.12632)

```bibtex
@article{P0441,
  author = {Berenguer, Gemma and Feng, Qi and Shanthikumar, Jeyaveerasingam George and Xu, Lei},
  title = {{The Effects of Subsidies on Increasing Consumption through For‐Profit and Not‐For‐Profit Newsvendors}},
  journal = {Production and Operations Management},
  year = {2017},
  volume = {26},
  number = {6},
  pages = {1191--1206},
  doi = {10.1111/poms.12632},
  url = {https://doi.org/10.1111/poms.12632}
}
```

Sources: [DOI / publication](https://doi.org/10.1111/poms.12632) · [Crossref DOI metadata](https://api.crossref.org/works/10.1111/poms.12632) · [journals.sagepub.com](https://journals.sagepub.com/doi/10.1111/poms.12632) · [onlinelibrary.wiley.com](https://onlinelibrary.wiley.com/doi/full/10.1111/poms.12632)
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

The model retains the firm's complete best response and the sponsor's consumption objective. Numerical inputs use continuous uniform demand with a price-dependent support limit; price remains endogenous. Finite-response conditions and the smallest optimal quantity at full subsidy are retained, without replacing the problem by fixed prices or discretized demand.

The complete model above retains the source qualifications. Public inputs separate mathematical data from construction witnesses and generation-audit metadata. Reference results keep their actual solver status and objective. The checker recomputes model constraints and the submitted objective; it accepts other feasible solutions and does not certify global optimality from a status label.

**Source version:** The attached PDF is the peer-reviewed manuscript dated August 21, 2016. The reference on this page uses the formal journal issue published in 2017.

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

## Large instances · explicit market states

The contract/subsidy and retailer response keep their original dimensions. Large inputs now expose the underlying latent market regimes for the single random demand. The market type is unobserved when the leaders and retailer act. Its prior is uniform. Under type i, demand is drawn from its local demand band with probability 1−bᵢ. Otherwise the demand band k is selected with probability bₖ/Σb and demand is uniform inside that band. Bands tile the original support at the prevailing price. The heterogeneous fallback weights bᵢ increase between the two specified endpoints. The band transition matrix is symmetric and stochastic, so marginal demand is exactly the continuous original uniform law for all feasible prices. The original response graph and optimizer therefore apply. A subsequent sparse native model contains one conditional expectation of units sold per type and the common fallback expectation. Each conditional amount equals the type-specific local/fallback mixture; all amounts must add to the total computed by the original contract. The verifier integrates the kinked cash flows over every band, checks conditional and aggregate values and checks the original optimal response. Monetary and unit amounts are reported in original units. The output vector uses little-endian binary64 and deflate.
