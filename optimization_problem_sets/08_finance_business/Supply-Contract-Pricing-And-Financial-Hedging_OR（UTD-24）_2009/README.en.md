# Producer Wholesale Pricing and Retailer Purchasing with Financial Hedging

**English** · [简体中文](README.md#chinese)

**P0455** · Finance and Business

Cross-domain research: Warehousing, Logistics and Supply Chains.

**Source paper:** Supply Contracts with Financial Hedging

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

A producer sets a wholesale-price menu; the retailer uses observed financial information to arrange purchasing and hedging. Hedging redistributes purchasing funds across states while residual demand risk remains.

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

A producer commits to wholesale prices that depend on the security-price history observed at procurement. A cash-constrained retailer can trade on a self-financing basis to shift purchasing power across financial states, even though final demand remains uncertain. The producer anticipates how much the retailer will order under its expected spending limit and chooses the menu that maximizes expected operating profit.
<!-- benchmark:scenario-summary:end -->

Financial information unfolds during a single procurement period on binary trees of depths 20, 20 and 21. A separate wholesale quote can be set in each terminal financial state under the shared budget. Gurobi groups equal conditional demands, then verifies each leaf and a global dual bound. Use `--full-matrix` to construct the explicit leaf-by-leaf MIQCP. The direct decision counts for I001, I002 and I003 are at least 1,048,576, 1,048,576 and 2,097,152, respectively.

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Caldentey, René; Haugh, Martin B. (2009). Supply Contracts with Financial Hedging. Operations Research, 57(1), 47–65. [DOI: 10.1287/opre.1080.0521](https://doi.org/10.1287/opre.1080.0521)

```bibtex
@article{P0455,
  author = {Caldentey, René and Haugh, Martin B.},
  title = {{Supply Contracts with Financial Hedging}},
  journal = {Operations Research},
  year = {2009},
  volume = {57},
  number = {1},
  pages = {47--65},
  doi = {10.1287/opre.1080.0521},
  url = {https://doi.org/10.1287/opre.1080.0521}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/opre.1080.0521) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/opre.1080.0521) · [INFORMS publisher](https://pubsonline.informs.org/doi/10.1287/opre.1080.0521) · [Paper PDF](paper.pdf)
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

Small instances I001, I002 and I003 contain 193 × 129, 193 × 129, 193 × 129 variables × constraints, respectively (hedging model including quadratic and MAX constraints).

The instances fix the procurement date and specify a complete financial tree. All states share a budget multiplier, and node-level holdings must replicate terminal hedge gains from zero initial wealth. A feasible menu is globally optimal when its profit reaches the dual upper bound.

[Detailed model and notation](problem_description/model_details.md) · [Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.en.md)

## Generate, solve and check

Run the commands from this problem directory. Solving with Gurobi requires a valid license.

```shell
python -m pip install gurobipy
```

The generator writes graded inputs to a new directory, `new_inputs`. The solve and check examples use the supplied small instance I001.

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

[Solver source](solver_code/source/05_solver.py) · [Generator source](solver_code/source/04_instance_generator.py) · [Mathematical checker](solver_code/source/publication_check.py) · [Source manifest](solver_code/source_manifest.json)

<!-- benchmark:standard-submission:start -->
## Standard submissions

All ten instances share [solution_template.json](solution_template.json). In a copy, set `instance_sha256` to the SHA-256 of the selected instance file’s raw bytes. Fill in the fields below under `decisions`, remove the top-level `template` marker, and save the file as `my_solution.json`.

Decision fields are `instance_id`, `objective_value`, `wholesale_menu`, `quantities`, `lambda_value`, `response_arguments`.

Use the checker above, or run `tools/check_added_problems.py` from the repository root. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->
