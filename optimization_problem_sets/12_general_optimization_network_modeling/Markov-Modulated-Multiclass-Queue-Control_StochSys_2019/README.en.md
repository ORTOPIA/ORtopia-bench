# Multiclass Queue Share Allocation and Congestion Control Problem

**English** · [简体中文](README.md#chinese)

**P0467** · General Optimization and Network Modeling

**Source paper:** Optimal Control of Markov-Modulated Multiclass Many-Server Queues

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

Shared servers receive multiple customer classes, and some customers abandon the queue while waiting. The controller chooses the class shares of the waiting queue using observed information to reduce long-run average congestion cost.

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

A common random environment changes arrival, service and abandonment rates across customer classes. When the system is congested, the controller uses observed history to allocate the waiting queue among classes, with nonnegative shares that sum to one. A continuous-time diffusion describes the queues in heavy traffic. The controller minimizes the expected long-run average congestion cost, measured by a power of the Euclidean norm of the class queue lengths.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Arapostathis, Ari; Das, Anirban; Pang, Guodong; Zheng, Yi. (2019). Optimal Control of Markov-Modulated Multiclass Many-Server Queues. Stochastic Systems, 9(2), 155–181. [DOI: 10.1287/stsy.2019.0029](https://doi.org/10.1287/stsy.2019.0029)

```bibtex
@article{P0467,
  author = {Arapostathis, Ari and Das, Anirban and Pang, Guodong and Zheng, Yi},
  title = {{Optimal Control of Markov-Modulated Multiclass Many-Server Queues}},
  journal = {Stochastic Systems},
  year = {2019},
  volume = {9},
  number = {2},
  pages = {155--181},
  doi = {10.1287/stsy.2019.0029},
  url = {https://doi.org/10.1287/stsy.2019.0029}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/stsy.2019.0029) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/stsy.2019.0029) · [INFORMS publisher](https://pubsonline.informs.org/doi/10.1287/stsy.2019.0029) · [Paper PDF](paper.pdf)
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

In the instances, all classes have the same stationary-average service rate and the same stationary-average abandonment rate. The workload distribution and minimum Euclidean norm then certify a constant queue-share policy. History-dependent policies require separate checks of admissibility and attainment.

[Detailed model and notation](problem_description/model_details.md) · [Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.en.md)

## Generate, solve and check

Run the commands from this problem directory.

The generator writes graded inputs to a new directory, `new_inputs`. The solve and check examples use the supplied small instance I001.

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

[Solver source](solver_code/source/05_solver.py) · [Generator source](solver_code/source/04_instance_generator.py) · [Mathematical checker](solver_code/source/publication_check.py) · [Source manifest](solver_code/source_manifest.json)

Each large instance controls a single system of queue classes sharing one allocation simplex. For a constant allocation, each class's mean queue equals its share times the stationary mean positive workload. The solver uses one queue mean and one centered in-service mean per class. Stationary flow balance links them and all classes share a single total in-service mean. Minimizing the sum of squared mean queues gives the same allocation as the exact workload integral. The pointwise simplex bound in the original diffusion covers state-dependent policies as well.

For large inputs, submit any feasible constant allocation as a list of rational shares or as compressed unsigned integer numerators with a common denominator, as in the reference solution. The checker recomputes the average cost for that allocation and verifies optimality if claimed.

<!-- benchmark:standard-submission:start -->
## Standard submissions

All ten instances share [solution_template.json](solution_template.json). In a copy, set `instance_sha256` to the SHA-256 of the selected instance file’s raw bytes. Fill in the fields below under `decisions`, remove the top-level `template` marker, and save the file as `my_solution.json`.

Decision fields are `U`.

- `U` — `{"kind": "constant", "u_exact": "One rational class share per component."}`

For common stationary-average service and abandonment rates, the checker certifies a constant simplex policy by the workload law and the minimum Euclidean norm. A history-dependent policy can require a separate admissibility and equality proof.

Use the checker above, or run `tools/check_added_problems.py` from the repository root. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->
