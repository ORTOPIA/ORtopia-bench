# What should the retailer charge and how much stock should it receive?

**English** · [简体中文](README.md#chinese)

**P0465** · Finance and Business

Cross-domain research: Warehousing, Logistics and Supply Chains.

**Source paper:** Dynamic Pricing and Inventory Control with Fixed Ordering Cost and Incomplete Demand Information

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

The retailer sets a price and an order-up-to level using current stock and past demand before the next demand realization.

Counts in the illustration are schematic and do not represent a solved instance.
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete selected LaTeX model is compiled below, preserving its original language, notation, objective, constraints and source qualifications. The vector pages can be enlarged. [LaTeX source](mathematical_model.tex).

![Mathematical model, page 1 of 6 pages](assets/mathematical_model/page-01.svg)

![Mathematical model, page 2 of 6 pages](assets/mathematical_model/page-02.svg)

![Mathematical model, page 3 of 6 pages](assets/mathematical_model/page-03.svg)

![Mathematical model, page 4 of 6 pages](assets/mathematical_model/page-04.svg)

![Mathematical model, page 5 of 6 pages](assets/mathematical_model/page-05.svg)

![Mathematical model, page 6 of 6 pages](assets/mathematical_model/page-06.svg)
<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

Before each period’s demand is known, a retailer sets its price and replenishment target using opening inventory and past prices, replenishments and demand. Each order incurs a fixed cost, and both surplus stock and backorders carry into the next period. The retailer learns from its demand history while choosing prices, order frequency and inventory levels to maximize expected average profit over the selling horizon after ordering, holding and backlog costs.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Chen, Boxiao; Simchi-Levi, David; Wang, Yining; Zhou, Yuan. (2022). Dynamic Pricing and Inventory Control with Fixed Ordering Cost and Incomplete Demand Information. Management Science, 68(8), 5684–5703. [DOI: 10.1287/mnsc.2021.4171](https://doi.org/10.1287/mnsc.2021.4171)

```bibtex
@article{P0465,
  author = {Chen, Boxiao and Simchi-Levi, David and Wang, Yining and Zhou, Yuan},
  title = {{Dynamic Pricing and Inventory Control with Fixed Ordering Cost and Incomplete Demand Information}},
  journal = {Management Science},
  year = {2022},
  volume = {68},
  number = {8},
  pages = {5684--5703},
  doi = {10.1287/mnsc.2021.4171},
  url = {https://doi.org/10.1287/mnsc.2021.4171}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/mnsc.2021.4171) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/mnsc.2021.4171) · [INFORMS publisher](https://pubsonline.informs.org/doi/10.1287/mnsc.2021.4171) · [Paper PDF](paper.pdf)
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

Small instances I001, I002 and I003 contain 200 × 100, 216 × 108, 240 × 120 variables × constraints, respectively (full-horizon offline benchmark).

The large instances contain 1,000,000, 1,000,100 and 1,000,200 sales periods. Each period contributes two variables and one inventory constraint to the full quadratic program solved to optimality by Gurobi.


The ten instances span 100 to 1,024 periods and use uniform demand shocks. The checker certifies a constant-price, two-target policy that attains the offline benchmark in this family. The paper’s learning algorithm has no initial observations for its residual distribution, so the cases separately evaluate fully specified policies.

[Detailed model and notation](problem_description/model_details.md) · [Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.en.md)

## Generate, solve and check

Run the commands from this problem directory. Solving with Gurobi requires a valid license.

```shell
python -m pip install "gurobipy>=13" numpy scipy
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

Decision fields are `policy`.

- `policy` — `{"price": "constant rational price", "ordinary_target": "ordinary order-up-to level", "terminal_target": "final order-up-to level"}`

The checker certifies the attaining constant-price, two-target policy within the uniform-demand inventory family and its strict-order and setup-saving premises. Other policy representations require a separate proof.

Use the checker above, or run `tools/check_added_problems.py` from the repository root. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->
