# Supplier and Retailer Profit Sharing, Wholesale Pricing, and Capacity Planning Problem

**English** · [简体中文](README.md#chinese)

**P0456** · Warehousing, Logistics and Supply Chains

Cross-domain research: Finance and Business.

**Source paper:** Profit Sharing Agreements in Decentralized Supply Chains: A Distributionally Robust Approach

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

The retailer proposes a profit share, the supplier responds with a wholesale price, and the retailer selects capacity, evaluating worst-case payoffs under shared moment information.

Counts in the illustration are schematic and do not represent a solved instance.
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete selected LaTeX model is compiled below, preserving its original language, notation, objective, constraints and source qualifications. The vector pages can be enlarged. [LaTeX source](mathematical_model.tex).

![Mathematical model, page 1 of 4 pages](assets/mathematical_model/page-01.svg)

![Mathematical model, page 2 of 4 pages](assets/mathematical_model/page-02.svg)

![Mathematical model, page 3 of 4 pages](assets/mathematical_model/page-03.svg)

![Mathematical model, page 4 of 4 pages](assets/mathematical_model/page-04.svg)
<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

The retail price and demand are both uncertain when a retailer and a supplier negotiate a profit-sharing agreement. Both know the same means, variances and covariance, and each evaluates its payoff under the worst compatible distribution. The retailer proposes a share, the supplier quotes a wholesale price, and the retailer then chooses capacity. The retailer anticipates these responses when choosing the agreement that maximizes its payoff.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Fu, Qi; Sim, Chee-Khian; Teo, Chung-Piaw. (2018). Profit Sharing Agreements in Decentralized Supply Chains: A Distributionally Robust Approach. Operations Research, 66(2), 500–513. [DOI: 10.1287/opre.2017.1677](https://doi.org/10.1287/opre.2017.1677)

```bibtex
@article{P0456,
  author = {Fu, Qi and Sim, Chee-Khian and Teo, Chung-Piaw},
  title = {{Profit Sharing Agreements in Decentralized Supply Chains: A Distributionally Robust Approach}},
  journal = {Operations Research},
  year = {2018},
  volume = {66},
  number = {2},
  pages = {500--513},
  doi = {10.1287/opre.2017.1677},
  url = {https://doi.org/10.1287/opre.2017.1677}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/opre.2017.1677) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/opre.2017.1677) · [INFORMS publisher](https://pubsonline.informs.org/doi/10.1287/opre.2017.1677) · [Paper PDF](paper.pdf)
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

The instances use Model M under common information. A transformed wholesale price is the outer contract’s sole independent decision, with capacity and contract terms recovered from the same sharing relation. The cases have positive demand variance and satisfy the denominator conditions. Equation (22) governs the endpoints of the closed interval.

The three large instances also solve the worst-case joint distribution in (3) and (4) explicitly. Each case uses one contract and one 3×3 price–demand moment matrix. The respective inner linear programs contain 1,000,001, 1,000,002 and 1,000,003 probability variables coupled by total mass, mean demand and the second demand moment. At the recovered outer capacity `Q`, a distribution on two support points attains an analytic lower bound valid for the original unrestricted ambiguity set. The feasibility checker also accepts other distributions satisfying all input moments.

[Detailed model and notation](problem_description/model_details.md) · [Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.en.md)

## Generate, solve and check

Run the commands from this problem directory. Solving with Gurobi requires a valid license.

```shell
python -m pip install gurobipy numpy
```

The generator writes graded inputs to a new directory, `new_inputs`. The solve and check examples use the supplied small instance I001.

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

The following command regenerates and solves large instance I001 within one 3600-second budget, writing `instance.json` and `solution.json` into `replay_I001`.

```shell
python generator.py --scale large --single-case I001 --seed 20260727 --time-limit 3600 --out replay_I001
```

[Solver source](solver_code/source/05_solver.py) · [Generator source](solver_code/source/04_instance_generator.py) · [Mathematical checker](solver_code/source/publication_check.py) · [Source manifest](solver_code/source_manifest.json)

The inner solver chooses the demand CDF at every ordered support point except the final point, where the CDF equals one. Adjacent values must be nondecreasing and their differences recover the atom masses. The two moment equations impose mean demand and its second moment. The first native inner LP has 1,000,000 columns and 1,000,001 rows, including 999,999 adjacent monotonicity inequalities. The outer model chooses one contract parameter. Submit either `probabilities_f64z` in the original atom order or `cdf_demand_f64z` in ascending order of demand, omitting the terminal one. Both encodings use little-endian float64, zlib and Base64.

<!-- benchmark:standard-submission:start -->
## Standard submissions

All ten instances share [solution_template.json](solution_template.json). In a copy, set `instance_sha256` to the SHA-256 of the selected instance file’s raw bytes. Fill in the fields below under `decisions`, remove the top-level `template` marker, and save the file as `my_solution.json`.

Decision fields are `instance_id`, `objective_value`, `variables`.

- `variables` — `{"model_variables": {"s": null, "A": null, "U": null, "x": null, "q0": null, "t0": null, "z0": null, "y0": null, "g0": null, "alpha": null, "q": null, "p": null, "r": null, "v": null, "t": null, "z": null, "y": null, "u": null}}`

For an input with `ambiguity_support`, also provide `decisions.variables.worst_case_law`. Its `probabilities_f64z` contains every probability in the support order specified by the input. Encode the little-endian float64 vector as bytes, compress with zlib, then encode with Base64. Its `gross_revenue` field holds `Σ pᵢ Pᵢ min(Dᵢ,Q)` under this distribution. The `objective_value` decision holds retailer profit (21). The support construction and probability encoder are available as [moment_atoms and moment_pack](solver_code/source/moment_market.py).

Use the checker above, or run `tools/check_added_problems.py` from the repository root. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->
