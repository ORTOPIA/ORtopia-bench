# Truck and Drone Deployment, Delivery Routing, and Waiting-Time Planning Problem

**English** · [简体中文](README.md#chinese)

**P0470** · Unmanned Aerial Vehicles

Cross-domain research: Warehousing, Logistics and Supply Chains.

**Source paper:** The multi-visit drone-assisted routing problem with soft time windows and stochastic truck travel times

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

A truck leaves and returns to one depot. Its drone launches from a truck stop, serves multiple customers on one sortie, and rejoins the truck. Routing and waiting decisions account for endurance, uncertain truck speeds, and soft time-window penalties.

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

An operator dispatches truck–drone pairs from a single depot. A drone can serve several customers on one flight and rejoin its truck at a later stop. Truck speeds depend on road conditions, so either vehicle may have to wait at a rendezvous. The operator chooses deployments, routes and customer assignments in advance, then schedules service in each traffic scenario. The objective is to minimize operating costs and average time-window penalties subject to payload and endurance limits.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Meng, Shanshan; Li, Dong; Liu, Jiyin; Chen, Yanru. (2024). The multi-visit drone-assisted routing problem with soft time windows and stochastic truck travel times. Transportation Research Part B: Methodological, 190, 103101. [DOI: 10.1016/j.trb.2024.103101](https://doi.org/10.1016/j.trb.2024.103101)

```bibtex
@article{P0470,
  author = {Meng, Shanshan and Li, Dong and Liu, Jiyin and Chen, Yanru},
  title = {{The multi-visit drone-assisted routing problem with soft time windows and stochastic truck travel times}},
  journal = {Transportation Research Part B: Methodological},
  year = {2024},
  volume = {190},
  pages = {103101},
  doi = {10.1016/j.trb.2024.103101},
  url = {https://doi.org/10.1016/j.trb.2024.103101}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trb.2024.103101) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trb.2024.103101) · [Elsevier publisher](https://linkinghub.elsevier.com/retrieve/pii/S019126152400225X) · [Paper PDF](paper.pdf)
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

The model charges for early or late customer service and late depot returns in each scenario, using the finite large constant in the input. Three of the ten cases have optimality results. The other seven have verified feasible assignments, comprising three time-limited incumbents and four reconstructed assignments.

[Detailed model and notation](problem_description/model_details.md) · [Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.en.md)

## Generate, solve and check

Run the commands from this problem directory. Solving with Gurobi requires a valid license.

```shell
python -m pip install gurobipy numpy scipy
```

The generator writes graded inputs to a new directory, `new_inputs`. The solve and check examples use the supplied small instance I001.

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

[Solver source](solver_code/source/05_solver.py) · [Generator source](solver_code/source/04_instance_generator.py) · [Mathematical checker](solver_code/source/publication_check.py) · [Source manifest](solver_code/source_manifest.json)

One truck and one drone share a first-stage delivery route. The cases have 250,000, 250,020 and 250,040 observable weather outcomes. Truck dwell at each of four customer stops can be chosen separately after the weather is observed. The checker replays the original time-window, synchronization and cost rows in every outcome. The direct decision counts for I001, I002 and I003 are at least 1,000,000, 1,000,080 and 1,000,160, respectively.

<!-- benchmark:standard-submission:start -->
## Standard submissions

All ten instances share [solution_template.json](solution_template.json). In a copy, set `instance_sha256` to the SHA-256 of the selected instance file’s raw bytes. Fill in the fields below under `decisions`, remove the top-level `template` marker, and save the file as `my_solution.json`.

Decision fields are `instance_id`, `objective_value`, `variables`.

- `variables` — `{"alpha": [], "bar_tau": [], "beta": [], "delta": [], "delta_minus": [], "delta_plus": [], "e": [], "gamma": [], "hat_tau": [], "hat_y": [], "lambda": [], "omega": [], "phi": [], "tau": [], "u": [], "w": [], "x": [], "y": [], "z": []}`

Use the checker above, or run `tools/check_added_problems.py` from the repository root. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->
