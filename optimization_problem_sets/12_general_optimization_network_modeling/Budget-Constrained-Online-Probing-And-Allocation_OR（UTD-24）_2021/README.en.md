# Arrival Probing, Acceptance, and Rejection Problem

**English** · [简体中文](README.md#chinese)

**P0458** · General Optimization and Network Modeling

**Source paper:** Online Allocation and Pricing: Constant Regret via Bellman Inequalities

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

Each arrival may be accepted, rejected, or probed before a second accept/reject decision. Acceptance and probing consume separate budgets, and rewards are hidden until revealed.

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

Requests arrive one at a time. The controller sees the public type first, then either accepts, rejects or spends a probe to learn the reward before deciding. Acceptance and probing draw on separate budgets. Each period, a linear program uses remaining resources and expected arrivals to score the available actions, balancing an immediate reward against the resources left for later requests.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Vera, Alberto; Banerjee, Siddhartha; Gurvich, Itai. (2021). Online Allocation and Pricing: Constant Regret via Bellman Inequalities. Operations Research, 69(3), 821–840. [DOI: 10.1287/opre.2020.2061](https://doi.org/10.1287/opre.2020.2061)

```bibtex
@article{P0458,
  author = {Vera, Alberto and Banerjee, Siddhartha and Gurvich, Itai},
  title = {{Online Allocation and Pricing: Constant Regret via Bellman Inequalities}},
  journal = {Operations Research},
  year = {2021},
  volume = {69},
  number = {3},
  pages = {821--840},
  doi = {10.1287/opre.2020.2061},
  url = {https://doi.org/10.1287/opre.2020.2061}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/opre.2020.2061) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/opre.2020.2061) · [INFORMS publisher](https://pubsonline.informs.org/doi/10.1287/opre.2020.2061) · [Paper PDF](paper.pdf)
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

Small instances I001, I002 and I003 contain 262 × 132, 262 × 132, 262 × 132 variables × constraints, respectively (each primary allocation LP with 64 reward outcomes).

The instances execute Algorithm 2 in its prescribed information order and report the realized total reward alongside a conditional offline benchmark. That benchmark observes the full public-type sequence and averages over hidden subtypes. The optimality certificates cover the linear subproblems used in execution.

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

The large instances contain about 333,000 public types, each with two positive-probability reward outcomes. Two periods share one hiring slot. Before revealing the observed type, Algorithm 2 solves a full Eq. (7) LP. Each individual LP has at least one million variables and one million rows. The checker validates its primal and dual certificates, then replays the realized policy, conditional offline DP and optimal-face diagnostics.

<!-- benchmark:standard-submission:start -->
## Standard submissions

All ten instances share [solution_template.json](solution_template.json). In a copy, set `instance_sha256` to the SHA-256 of the selected instance file’s raw bytes. Fill in the fields below under `decisions`, remove the top-level `template` marker, and save the file as `my_solution.json`.

Decision fields are `instance_id`, `objective_value`, `variables`.

- `variables` — `{"algorithm2_periods": [{"first_action": null, "second_action": null}]}`

Use the checker above, or run `tools/check_added_problems.py` from the repository root. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->
