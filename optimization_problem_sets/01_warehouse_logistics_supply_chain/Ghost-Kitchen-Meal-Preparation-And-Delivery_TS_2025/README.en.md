# Ghost-Kitchen Preparation Scheduling and Meal Delivery Planning Problem

**English** · [简体中文](README.md#chinese)

**P0461** · Warehousing, Logistics and Supply Chains

Cross-domain research: Industrial Production and Scheduling.

**Source paper:** The Restaurant Meal Delivery Problem with Ghost Kitchens

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

Dedicated cooks prepare observed orders, and the shared fleet departs after preparation. Cooking and delivery are coordinated with freshness, vehicle returns, and delivery delay.

Counts in the illustration are schematic and do not represent a solved instance.
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete selected LaTeX model is compiled below, preserving its original language, notation, objective, constraints and source qualifications. The vector pages can be enlarged. [LaTeX source](mathematical_model.tex).

![Mathematical model, page 1 of 7 pages](assets/mathematical_model/page-01.svg)

![Mathematical model, page 2 of 7 pages](assets/mathematical_model/page-02.svg)

![Mathematical model, page 3 of 7 pages](assets/mathematical_model/page-03.svg)

![Mathematical model, page 4 of 7 pages](assets/mathematical_model/page-04.svg)

![Mathematical model, page 5 of 7 pages](assets/mathematical_model/page-05.svg)

![Mathematical model, page 6 of 7 pages](assets/mathematical_model/page-06.svg)

![Mathematical model, page 7 of 7 pages](assets/mathematical_model/page-07.svg)
<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A ghost kitchen has cooks dedicated to particular food types and a shared delivery fleet. As orders arrive, the dispatcher can revise preparation and delivery plans while preserving work already started. A vehicle can collect only prepared meals and must deliver them within their freshness limits. The dispatcher coordinates cooking starts, vehicle trips and departure times to minimize the expected cumulative increase in delay as plans are updated.
<!-- benchmark:scenario-summary:end -->


The same kitchen, two cooks and two delivery vans serve every scenario. The first two orders can be observed before the early cooking commitment. Later orders have distinct delivery addresses and food types. For each realized order, vehicle and possible dispatch period in a positive-probability history, the original model includes a dispatch binary and a separate vehicle-return inequality A6. This gives at least 1,122,448, 1,148,160, 1,174,000 variables and as many constraints, respectively. Late orders with identical scheduling and travel data can share a contingent schedule. Gurobi solves the coupled early commitments and recourse schedules. The checker replays all addressed orders and verifies the optimum with an independent clock-forward dynamic program.

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Neria, Gal; Hildebrandt, Florentin D.; Tzur, Michal; Ulmer, Marlin W. (2025). The Restaurant Meal Delivery Problem with Ghost Kitchens. Transportation Science, 59(2), 433–450. [DOI: 10.1287/trsc.2024.0510](https://doi.org/10.1287/trsc.2024.0510)

```bibtex
@article{P0461,
  author = {Neria, Gal and Hildebrandt, Florentin D. and Tzur, Michal and Ulmer, Marlin W.},
  title = {{The Restaurant Meal Delivery Problem with Ghost Kitchens}},
  journal = {Transportation Science},
  year = {2025},
  volume = {59},
  number = {2},
  pages = {433--450},
  doi = {10.1287/trsc.2024.0510},
  url = {https://doi.org/10.1287/trsc.2024.0510}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/trsc.2024.0510) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/trsc.2024.0510) · [INFORMS publisher](https://pubsonline.informs.org/doi/10.1287/trsc.2024.0510) · [Paper PDF](paper.pdf)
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

The instances have two dedicated cooks, two vehicles and unit preparation times. Orders are revealed in two waves on a binary history tree of depth 2 to 4, and order capture ends before period two. Travel times and freshness limits require each order to leave in its completion period.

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

<!-- benchmark:standard-submission:start -->
## Standard submissions

All ten instances share [solution_template.json](solution_template.json). In a copy, set `instance_sha256` to the SHA-256 of the selected instance file’s raw bytes. Fill in the fields below under `decisions`, remove the top-level `template` marker, and save the file as `my_solution.json`.

Decision fields are `variables`.

Use the checker above, or run `tools/check_added_problems.py` from the repository root. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->
