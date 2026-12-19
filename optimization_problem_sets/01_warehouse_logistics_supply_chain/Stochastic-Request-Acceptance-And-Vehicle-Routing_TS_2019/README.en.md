# Single-Vehicle Service Request Acceptance, Routing, and Waiting Problem

**English** · [简体中文](README.md#chinese)

**P0459** · Warehousing, Logistics and Supply Chains

**Source paper:** Offline–Online Approximate Dynamic Programming for Dynamic Vehicle Routing with Stochastic Requests

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

A single vehicle accepts new requests, chooses its next stop, or waits, while preserving committed service and a feasible return to the depot within the workday.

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

A service vehicle leaves its depot with a set of booked customers. During the day, new requests appear at uncertain times and locations. The driver can accept or reject each request and choose the next stop or wait in place. Every acceptance creates a commitment, so each decision must leave time to finish all assigned visits and return to the depot. The objective is to maximize the expected number of new requests accepted and served.
<!-- benchmark:scenario-summary:end -->


One vehicle must visit a previously committed customer. On arrival it observes a specific request address in each of two regions. It chooses which requests to accept and must return to the depot by the deadline. The three large cases have 1,000,000, 1,002,001 and 1,004,004 distinct positive-probability address pairs. Each contributes a reachable state value and at least one action inequality in the original Bellman LP. Gurobi solves the equivalent two-objective Bellman LP after relabeling addresses with identical road travel data. The checker recomputes the attainable service count for every pair and verifies the original feasible actions.

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Ulmer, Marlin W.; Goodson, Justin C.; Mattfeld, Dirk C.; Hennig, Marco. (2019). Offline–Online Approximate Dynamic Programming for Dynamic Vehicle Routing with Stochastic Requests. Transportation Science, 53(1), 185–202. [DOI: 10.1287/trsc.2017.0767](https://doi.org/10.1287/trsc.2017.0767)

```bibtex
@article{P0459,
  author = {Ulmer, Marlin W. and Goodson, Justin C. and Mattfeld, Dirk C. and Hennig, Marco},
  title = {{Offline–Online Approximate Dynamic Programming for Dynamic Vehicle Routing with Stochastic Requests}},
  journal = {Transportation Science},
  year = {2019},
  volume = {53},
  number = {1},
  pages = {185--202},
  doi = {10.1287/trsc.2017.0767},
  url = {https://doi.org/10.1287/trsc.2017.0767}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/trsc.2017.0767) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/trsc.2017.0767) · [INFORMS publisher](https://pubsonline.informs.org/doi/10.1287/trsc.2017.0767) · [Paper PDF](paper.pdf)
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

Small instances I001, I002 and I003 contain 100 × 190, 103 × 197, 105 × 201 variables × constraints, respectively (reachable-state model for one vehicle).

In all ten instances, service at the current location occurs on departure. Waiting preserves both old and newly accepted assignments. The vehicle can return to the depot once service at the current location leaves no other outstanding assignment. Its first such return ends the day, with no terminal arrivals.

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
