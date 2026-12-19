# Choosing daily routes for less-than-truckload freight

**English** · [简体中文](README.md#chinese)

**P0460** · Warehousing, Logistics and Supply Chains

**Source paper:** The Dynamic Freight Routing Problem for Less-Than-Truckload Carriers

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

The carrier allocates pallets to scheduled terminal movements or overnight holding. Freight reaching the lateness threshold is transferred to a third party under the transition rule.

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

A less-than-truckload carrier moves pallets on a fixed cyclic trailer schedule. Each day it uses the freight already at its terminals and the available departures to decide which pallets to consolidate and which to hold overnight. New freight appears after dispatch, and a lateness rule sends overdue freight to an outside carrier. The operator chooses load plans within trailer capacities and permitted transfers to maximize discounted net revenue after lateness and outsourcing costs.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Baubaid, Ahmad; Boland, Natashia; Savelsbergh, Martin. (2023). The Dynamic Freight Routing Problem for Less-Than-Truckload Carriers. Transportation Science, 57(3), 717–740. [DOI: 10.1287/trsc.2022.1190](https://doi.org/10.1287/trsc.2022.1190)

```bibtex
@article{P0460,
  author = {Baubaid, Ahmad and Boland, Natashia and Savelsbergh, Martin},
  title = {{The Dynamic Freight Routing Problem for Less-Than-Truckload Carriers}},
  journal = {Transportation Science},
  year = {2023},
  volume = {57},
  number = {3},
  pages = {717--740},
  doi = {10.1287/trsc.2022.1190},
  url = {https://doi.org/10.1287/trsc.2022.1190}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/trsc.2022.1190) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/trsc.2022.1190) · [INFORMS publisher](https://pubsonline.informs.org/doi/10.1287/trsc.2022.1190) · [Paper PDF](paper.pdf)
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

Small instances I001, I002 and I003 contain 100 × 1,568, 112 × 1,594, 120 × 1,788 variables × constraints, respectively (reachable inventory states and their feasible dispatch actions).

The instances have 3 to 5 terminals and cycles of 3 to 4 days. A daily joint freight manifest has up to four possible outcomes with at most four pallets each. All dispatch actions together must generate at most 128 reachable states, and freight must clear before its next release.

[Detailed model and notation](problem_description/model_details.md) · [Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.en.md)

## Generate, solve and check

Run the commands from this problem directory. Use Python 3.10 or later. Solving with Gurobi requires a valid license.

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

One scheduled departure serves a 23-, 24- or 25-day calendar with 20 potential shipments. Every nonempty pending set on the final day admits a real shipping or outsourcing choice. Full Bellman backward induction computes each action and the initial value. Each case has at least 1,048,575 direct decision variables.

<!-- benchmark:standard-submission:start -->
## Standard submissions

All ten instances share [solution_template.json](solution_template.json). In a copy, set `instance_sha256` to the SHA-256 of the selected instance file’s raw bytes. Fill in the fields below under `decisions`, remove the top-level `template` marker, and save the file as `my_solution.json`.

Decision fields are `variables`.

Use the checker above, or run `tools/check_added_problems.py` from the repository root. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->
