# Multistage Distribution Operation and Storage Planning under Component Failures

**English** · [简体中文](README.md#chinese)

**P0436** · Energy and Infrastructure

**Source paper:** Optimal Power Flow in Distribution Networks under N − 1 Disruptions: A Multi-stage Stochastic Programming Approach

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0436 mathematical model, page 1 of 5](assets/mathematical_model/page-01.svg)

![P0436 mathematical model, page 2 of 5](assets/mathematical_model/page-02.svg)

![P0436 mathematical model, page 3 of 5](assets/mathematical_model/page-03.svg)

![P0436 mathematical model, page 4 of 5](assets/mathematical_model/page-04.svg)

![P0436 mathematical model, page 5 of 5](assets/mathematical_model/page-05.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

The large cases optimize storage investment and dispatch on the original 13-bus distribution grid with 17 equipment-failure events and one six-period information tree. Each original storage site has 50, 52 or 54 individually metered converters, respectively. Device ratings admit separate dispatch while serving the same nodal load. Proportional energy and power capacities, efficiency intercepts and per-MVA investment costs allow exact aggregation in the Gurobi solve. The resulting device-level controls are supplied as numeric arrays or shape-tagged compressed little-endian float64 arrays. Even when two changes cancel at the bus, the checker verifies each converter’s limits, efficiency, inventory and inheritance across histories.

A distribution-network planner first sizes storage power capacity, then plans operation through possible line or generator failures and subsequent recoveries. Further failures may occur after recovery, and later decisions must use only observed history while inheriting generation levels, battery energy, and installed capacity. Each stage respects supply-demand balance, network and voltage limits, generator ramping, and storage requirements. The objective minimizes one-time storage investment plus expected operating and imbalance costs over the sequence of uncertain disruptions.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Yang, Haoxiang; Nagarajan, Harsha. (2022). Optimal Power Flow in Distribution Networks Under N – 1 Disruptions: A Multistage Stochastic Programming Approach. INFORMS Journal on Computing, 34(2), 690–709. [DOI: 10.1287/ijoc.2021.1080](https://doi.org/10.1287/ijoc.2021.1080)

```bibtex
@article{P0436,
  author = {Yang, Haoxiang and Nagarajan, Harsha},
  title = {{Optimal Power Flow in Distribution Networks Under N -- 1 Disruptions: A Multistage Stochastic Programming Approach}},
  journal = {INFORMS Journal on Computing},
  year = {2022},
  volume = {34},
  number = {2},
  pages = {690--709},
  doi = {10.1287/ijoc.2021.1080},
  url = {https://doi.org/10.1287/ijoc.2021.1080}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/ijoc.2021.1080) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/ijoc.2021.1080) · [INFORMS publisher](https://pubsonline.informs.org/doi/10.1287/ijoc.2021.1080)
<!-- benchmark:paper-citation:end -->


| File or directory | Contents |
| --- | --- |
| [paper.pdf](paper.pdf) | Source paper |
| [mathematical_model.tex](mathematical_model.tex) | Mathematical model |
| [generator.py](generator.py) | Standalone construction, solving and validation |
| [data_instances/README.en.md](data_instances/README.en.md) | 3 small, 4 medium and 3 large instances with results |
| [problem_description/with_symbols](problem_description/with_symbols) | Symbolic descriptions in Chinese and English |
| [problem_description/without_symbols](problem_description/without_symbols) | Plain-language descriptions in Chinese and English |
| [solver_code](solver_code) | Solver, checker and source manifest |

The model includes the confirmed execution clarification: distinguish the observed and next event, use given initial inventory and signed physical-edge flows, and set beyond-horizon continuation to zero.

Construction freezes base data, constructs a complete feasible witness, calibrates controlled bounds, and checks every original equation and constraint effectiveness. Public `instance.json` files exclude construction witnesses and answers; results are stored separately in `solution.json`.

All 10 results are Gurobi `OPTIMAL` and passed independent original-equation verification.

Run `python generator.py --help` for generation, solve and check options. Generation does not optimize by default; explicit solves require `gurobipy` and a valid license.

```shell
python generator.py --output-dir generated --scale all --seed 20261113
python generator.py --check --instance data_instances/small/I001/instance.json --solution data_instances/small/I001/solution.json
```


<!-- benchmark:standard-submission:start -->
Standard submission: all ten instances of this problem share [solution_template.json](solution_template.json) in the problem directory. In a copy, enter the SHA-256 of the selected instance file and your own decisions. Remove the top-level `template` marker and save as `my_solution.json`. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->
