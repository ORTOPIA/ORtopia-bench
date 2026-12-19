# Customer Routing, Server Assignment, and Payoff Learning Problem

**English** · [简体中文](README.md#chinese)

**P0468** · General Optimization and Network Modeling

**Source paper:** Learning Payoffs While Routing in Skill-Based Queues

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

The dispatcher routes waiting customers to compatible servers. The payoff from each match becomes observable only when service finishes and informs later routing decisions.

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

A service system matches customer types to servers and learns the reward of a match only when service finishes. Waiting customers may be rerouted, while service already in progress must continue. The dispatcher uses completed-service records to choose between exploring unfamiliar matches and assigning customers to known high-reward servers. Assignments must respect compatibility, queue stability and workload slack while maximizing the long-run expected reward per unit time.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

van Kempen, Sanne; Sanders, Jaron; Sloothaak, Fiona; Wolf, Maarten G. (2026). Learning Payoffs While Routing in Skill-Based Queues. Stochastic Systems, 16(2), 140–164. [DOI: 10.1287/stsy.2024.0095](https://doi.org/10.1287/stsy.2024.0095)

```bibtex
@article{P0468,
  author = {van Kempen, Sanne and Sanders, Jaron and Sloothaak, Fiona and Wolf, Maarten G.},
  title = {{Learning Payoffs While Routing in Skill-Based Queues}},
  journal = {Stochastic Systems},
  year = {2026},
  volume = {16},
  number = {2},
  pages = {140--164},
  doi = {10.1287/stsy.2024.0095},
  url = {https://doi.org/10.1287/stsy.2024.0095}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/stsy.2024.0095) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/stsy.2024.0095) · [INFORMS publisher](https://pubsonline.informs.org/doi/10.1287/stsy.2024.0095) · [Paper PDF](paper.pdf)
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

The ten instances use complete, nondegenerate compatibility networks of order 2 to 4. A flow linear program bounds the reward rate. The checker uses limiting flows on each route to verify that the adaptive first-come, first-served policy with vanishing exploration attains that bound.

[Detailed model and notation](problem_description/model_details.md) · [Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.en.md)

## Generate, solve and check

Run the commands from this problem directory.

```shell
python -m pip install numpy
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

Decision fields are `policy`, `limiting_route_flows`.

- `policy` — `adaptive_fcfs_vanishing_exploration`
- `limiting_route_flows` — Row-major limiting rates, one per compatible customer/server pair.

The compact submission identifies the published adaptive FCFS policy with vanishing exploration and supplies its limiting flow on each route. The checker certifies this policy on eligible complete, nondegenerate queue networks of order two to four. A different stabilizing policy requires a separate attainment proof.

Use the checker above, or run `tools/check_added_problems.py` from the repository root. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->
