# Preventive AC Dispatch with Generator and Voltage Responses to Contingencies

**English** · [简体中文](README.md#chinese)

**P0438** · Energy and Infrastructure

**Source paper:** Recent Developments in Security-Constrained AC Optimal Power Flow: Overview of Challenge 1 in the ARPA-E Grid Optimization Competition

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0438 mathematical model, page 1 of 4](assets/mathematical_model/page-01.svg)

![P0438 mathematical model, page 2 of 4](assets/mathematical_model/page-02.svg)

![P0438 mathematical model, page 3 of 4](assets/mathematical_model/page-03.svg)

![P0438 mathematical model, page 4 of 4](assets/mathematical_model/page-04.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A power-system operator jointly selects normal and contingency operating points for generation, voltages, line flows, and reactive compensation. Outages remove specified equipment, while remaining generators respond to frequency decline and voltage-control requirements within output, voltage, and line-rating limits. All operating states follow alternating-current network relationships. Supply-demand imbalances and overload allowances at line ends incur costs. The objective combines normal generation and normal-state violation costs with the average penalty across the supplied contingency set.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Aravena, Ignacio; Molzahn, Daniel K.; Zhang, Shixuan; Petra, Cosmin G.; Curtis, Frank E.; Tu, Shenyinying; Wächter, Andreas; Wei, Ermin; Wong, Elizabeth; Gholami, Amin; Sun, Kaizhao; Sun, Xu Andy; Elbert, Stephen T.; Holzer, Jesse T.; Veeramany, Arun. (2023). Recent Developments in Security-Constrained AC Optimal Power Flow: Overview of Challenge 1 in the ARPA-E Grid Optimization Competition. Operations Research, 71(6), 1997–2014. [DOI: 10.1287/opre.2022.0315](https://doi.org/10.1287/opre.2022.0315)

```bibtex
@article{P0438,
  author = {Aravena, Ignacio and Molzahn, Daniel K. and Zhang, Shixuan and Petra, Cosmin G. and Curtis, Frank E. and Tu, Shenyinying and W{\"{a}}chter, Andreas and Wei, Ermin and Wong, Elizabeth and Gholami, Amin and Sun, Kaizhao and Sun, Xu Andy and Elbert, Stephen T. and Holzer, Jesse T. and Veeramany, Arun},
  title = {{Recent Developments in Security-Constrained AC Optimal Power Flow: Overview of Challenge 1 in the ARPA-E Grid Optimization Competition}},
  journal = {Operations Research},
  year = {2023},
  volume = {71},
  number = {6},
  pages = {1997--2014},
  doi = {10.1287/opre.2022.0315},
  url = {https://doi.org/10.1287/opre.2022.0315}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/opre.2022.0315) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/opre.2022.0315) · [INFORMS publisher](https://pubsonline.informs.org/doi/10.1287/opre.2022.0315)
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

This is the explicitly amended main-paper model B: contingency averaging and terminal-voltage definitions, equation (7), squared active-flow self terms, online equipment domains, and a frequency-drop convention. It is not the full official competition model.

Construction freezes base data, constructs a complete feasible witness, calibrates controlled bounds, and checks every original equation and constraint effectiveness. Public `instance.json` files exclude construction witnesses and answers; results are stored separately in `solution.json`.

All 10 native incumbents passed independent feasibility checks and were then stopped with status `INTERRUPTED`. This certifies feasibility, not optimality.

Run `python generator.py --help` for generation, solve and check options. Generation does not optimize by default; explicit solves require `gurobipy` and a valid license.

```shell
python generator.py --output-dir generated --scale all --seed 20261113
python generator.py --check --instance data_instances/small/I001/instance.json --solution data_instances/small/I001/solution.json
```


<!-- benchmark:standard-submission:start -->
Standard submission: all ten instances of this problem share [solution_template.json](solution_template.json) in the problem directory. In a copy, enter the SHA-256 of the selected instance file and your own decisions. Remove the top-level `template` marker and save as `my_solution.json`. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->

The large cases have 1,000, 1,002 and 1,004 buses and the same numbers of distinct single-circuit outages. All conditions share the preventive active dispatch. The generator calibrates equipment and line limits against the AC power flow. Every bus can adjust shunt susceptance in every condition with compensating local generator output. Use --size to select the bus count. Gurobi optimizes the controls at fixed reference voltages and angles. The public checker recomputes polar flows, nodal balance, equipment limits and the original objective. The resulting schedules are feasible, with global optimality of the full nonlinear model open.
