# Customer Routing, Server Assignment, and Payoff Learning Problem

**English** · [简体中文](README.zh-CN.md)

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

[LaTeX source](mathematical_model.tex).

![Mathematical model, page 1 of 2 pages](assets/mathematical_model/page-01.svg)

![Mathematical model, page 2 of 2 pages](assets/mathematical_model/page-02.svg)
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
| [mathematical_model.tex](mathematical_model.tex) | Mathematical model |
| [generator.py](generator.py) | Standalone instance construction, solving and checking |
| [data_instances](data_instances) | Input files by tier |
| [problem_description/with_symbols](problem_description/with_symbols) | Chinese and English symbolic descriptions |
| [problem_description/without_symbols](problem_description/without_symbols) | Chinese and English plain-language descriptions |
| [solver_code](solver_code) | Solver, mathematical checker and source manifest |

## Decisions by tier

Small and medium instances evaluate long-run flows and the resulting reward rate. The large instance evaluates a lower bound on expected completion reward per unit time over a finite observation period.

[Symbolic statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Model details](problem_description/model_details.md)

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

[Large policy](solver_code/large/H002/solve.py) · [Solver source](solver_code/source/05_solver.py) · [Generator source](generator.py) · [Mathematical checker](feasibility_checker/archive/publication_check.py)

See the [model details](problem_description/model_details.md) for the medium capacity and reward encoding. The checker evaluates limiting flows. True payoff means are for scoring only.

For large cases the evaluator uses `--official-dir` to supply the registered instance and its private data for scoring.

<!-- benchmark:standard-submission:start -->
## Submission format

Select the template for your instance.

[Small I001](solutions/small/I001/solution_template.json) · [Medium I001](solutions/medium/I001/solution_template.json) · [Large](solution_template.json)
<!-- benchmark:standard-submission:end -->
