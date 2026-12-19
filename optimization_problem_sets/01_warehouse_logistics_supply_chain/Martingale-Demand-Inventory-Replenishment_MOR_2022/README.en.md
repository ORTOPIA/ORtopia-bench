# Inventory Replenishment Policy Selection Problem

**English** · [简体中文](README.md#chinese)

**P0457** · Warehousing, Logistics and Supply Chains

**Source paper:** Distributionally Robust Inventory Control When Demand Is a Martingale

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

Replenishment uses past demand before current demand is observed. Stock carries forward and shortages are backlogged, balancing worst-case holding and backorder costs under martingale demand.

Counts in the illustration are schematic and do not represent a solved instance.
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete selected LaTeX model is compiled below, preserving its original language, notation, objective, constraints and source qualifications. The vector pages can be enlarged. [LaTeX source](mathematical_model.tex).

![Mathematical model, page 1 of 2 pages](assets/mathematical_model/page-01.svg)

![Mathematical model, page 2 of 2 pages](assets/mathematical_model/page-02.svg)
<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

An inventory manager replenishes using past demand before observing demand for the current period. Leftover stock carries forward, and unfilled orders remain on backlog. Demand follows a martingale, so the conditional mean of the next demand equals the most recent observation. The manager chooses an order for each possible history, respecting the bounds on demand and post-order inventory while minimizing worst-case expected holding and backorder costs.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Xin, Linwei; Goldberg, David Alan. (2022). Distributionally Robust Inventory Control When Demand Is a Martingale. Mathematics of Operations Research, 47(3), 2387–2414. [DOI: 10.1287/moor.2021.1213](https://doi.org/10.1287/moor.2021.1213)

```bibtex
@article{P0457,
  author = {Xin, Linwei and Goldberg, David Alan},
  title = {{Distributionally Robust Inventory Control When Demand Is a Martingale}},
  journal = {Mathematics of Operations Research},
  year = {2022},
  volume = {47},
  number = {3},
  pages = {2387--2414},
  doi = {10.1287/moor.2021.1213},
  url = {https://doi.org/10.1287/moor.2021.1213}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/moor.2021.1213) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/moor.2021.1213) · [INFORMS publisher](https://pubsonline.informs.org/doi/10.1287/moor.2021.1213) · [Paper PDF](paper.pdf)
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

Small instances I001, I002 and I003 contain 708 × 1,102, 3,579 × 5,581, 21,520 × 33,578 variables × constraints, respectively (LP over the extreme martingale laws and their histories).

All three instances cover ten replenishment periods. The retailer can choose a different post-order inventory after each admissible demand history. The solver applies Theorems 3 and 7, exports contingent orders and checks them against the original recursions and exact objective. Each case has at least 1,972,818 direct decision variables.


The instances span 5 to 35 periods and specify the initial inventory independently of the common demand mean. A policy covers every admissible rational demand history. The paper’s policy and value theorems determine the worst-case conditional laws and their supports.

[Detailed model and notation](problem_description/model_details.md) · [Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.en.md)

## Generate, solve and check

Run the commands from this problem directory. Use Python 3.10 or later. The small instances use Gurobi and require a valid license.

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

Decision fields are `variables`, `objective_exact`.

Use the checker above, or run `tools/check_added_problems.py` from the repository root. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->
