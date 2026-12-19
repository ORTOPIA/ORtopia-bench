# Depot, Satellite, and Customer Delivery Route Selection Problem

**English** · [简体中文](README.md#chinese)

**P0463** · Warehousing, Logistics and Supply Chains

**Source paper:** A Chance-Constrained Two-Echelon Vehicle Routing Problem with Stochastic Demands

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

First-echelon vehicles shuttle between a depot and a satellite. Each second-echelon route returns to its satellite and meets its own capacity chance constraint.

Counts in the illustration are schematic and do not represent a solved instance.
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

Large trucks carry goods from a depot to satellites, where loads transfer directly to smaller vehicles for round trips to customers. Each small vehicle receives its entire load from one truck. Customer demand is uncertain, so the probability that total demand fits the vehicle must meet a threshold on each local route. The operator selects truck routes together with the local routes they supply, covering each customer exactly once at minimum transportation cost.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Sluijk, Natasja; Florio, Alexandre M.; Kinable, Joris; Dellaert, Nico; Van Woensel, Tom. (2023). A Chance-Constrained Two-Echelon Vehicle Routing Problem with Stochastic Demands. Transportation Science, 57(1), 252–272. [DOI: 10.1287/trsc.2022.1162](https://doi.org/10.1287/trsc.2022.1162)

```bibtex
@article{P0463,
  author = {Sluijk, Natasja and Florio, Alexandre M. and Kinable, Joris and Dellaert, Nico and Van Woensel, Tom},
  title = {{A Chance-Constrained Two-Echelon Vehicle Routing Problem with Stochastic Demands}},
  journal = {Transportation Science},
  year = {2023},
  volume = {57},
  number = {1},
  pages = {252--272},
  doi = {10.1287/trsc.2022.1162},
  url = {https://doi.org/10.1287/trsc.2022.1162}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/trsc.2022.1162) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/trsc.2022.1162) · [INFORMS publisher](https://pubsonline.informs.org/doi/10.1287/trsc.2022.1162) · [Paper PDF](paper.pdf)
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

Small instances I001, I002 and I003 contain 7,384 × 100, 7,746 × 102, 8,132 × 104 variables × constraints, respectively (complete two-echelon tour-tree cover).

The three large cases have 1,000,000, 1,000,004 and 1,000,008 customers. A common equiprobable weather front moves along the delivery cycle. Each site has demand n in 3n/4+1 consecutive states and 2n otherwise. Adjacent customer pairs meet the 75% service probability exactly. Non-neighbour arc costs equal the base tariff plus the shortest cyclic distance. The complete Gurobi master includes the empty tree, singleton trees and both directions of each admissible pair, yielding 3n+1 binary variables and n+1 constraints.


The checker uses NetworkX to solve a minimum-cost cover of the admissible singleton and two-customer routes independently.

Each instance has one depot, one satellite and a full joint demand law. The small cases have 99, 101 and 103 customers, eight joint demand outcomes and echelon capacities of 8 and 5. The medium and large cases have 4 and 5 customers respectively and capacities of 5 and 2. Every local route must fit its capacity with probability at least 3/4. All choices of the free customer index in the paper’s minimum tour-tree count give the same integer on these inputs.

[Detailed model and notation](problem_description/model_details.md) · [Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.en.md)

## Generate, solve and check

Run the commands from this problem directory. Use Python 3.10 or later. Solving with Gurobi requires a valid license.

```shell
python -m pip install "gurobipy>=13" numpy scipy networkx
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

Decision fields are `selected_trees`.

Use the checker above, or run `tools/check_added_problems.py` from the repository root. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->
