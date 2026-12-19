# Joint Base and Contingency AC Dispatch with Lines and Transformers

**English** · [简体中文](README.md#chinese)

**P0439** · Energy and Infrastructure

**Source paper:** A Decomposition Algorithm with Fast Identification of Critical Contingencies for Large-Scale Security-Constrained AC-OPF

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0439 mathematical model, page 1 of 7](assets/mathematical_model/page-01.svg)

![P0439 mathematical model, page 2 of 7](assets/mathematical_model/page-02.svg)

![P0439 mathematical model, page 3 of 7](assets/mathematical_model/page-03.svg)

![P0439 mathematical model, page 4 of 7](assets/mathematical_model/page-04.svg)

![P0439 mathematical model, page 5 of 7](assets/mathematical_model/page-05.svg)

![P0439 mathematical model, page 6 of 7](assets/mathematical_model/page-06.svg)

![P0439 mathematical model, page 7 of 7](assets/mathematical_model/page-07.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A power-system operator coordinates normal operation and every supplied single-equipment contingency across generators, AC lines, and transformers. Online generators in the affected regions adjust active power, while others retain normal active output; reactive-power response supports voltage control. Plans follow full AC-flow relationships together with output, voltage, and branch-rating requirements. Imbalance and overload allowances incur piecewise penalties. The objective balances normal generation costs with penalties in normal operation and across the complete contingency set.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Curtis, Frank E.; Molzahn, Daniel K.; Tu, Shenyinying; Wächter, Andreas; Wei, Ermin; Wong, Elizabeth. (2023). A Decomposition Algorithm with Fast Identification of Critical Contingencies for Large-Scale Security-Constrained AC-OPF. Operations Research, 71(6), 2031–2044. [DOI: 10.1287/opre.2023.2453](https://doi.org/10.1287/opre.2023.2453)

```bibtex
@article{P0439,
  author = {Curtis, Frank E. and Molzahn, Daniel K. and Tu, Shenyinying and W{\"{a}}chter, Andreas and Wei, Ermin and Wong, Elizabeth},
  title = {{A Decomposition Algorithm with Fast Identification of Critical Contingencies for Large-Scale Security-Constrained AC-OPF}},
  journal = {Operations Research},
  year = {2023},
  volume = {71},
  number = {6},
  pages = {2031--2044},
  doi = {10.1287/opre.2023.2453},
  url = {https://doi.org/10.1287/opre.2023.2453}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/opre.2023.2453) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/opre.2023.2453) · [INFORMS publisher](https://pubsonline.informs.org/doi/10.1287/opre.2023.2453) · [INFORMS publisher](https://pubsonline.informs.org/toc/opre/71/6)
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

The checked single-component-contingency formulation and disclosed transformer correction are retained. All supplied contingencies are optimized jointly.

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

Each large case couples one base dispatch with all single-equipment outages on a 708-, 709- or 710-bus AC network. The 1,417, 1,419 and 1,421 distinct outages provide at least 1,002,528, 1,005,362 and 1,008,200 adjustable post-contingency shunt controls, respectively. Each counted interval has positive width and a corresponding online generator can offset the change in reactive output while maintaining the original AC balance. The generator freezes network primitives, solves the original nonlinear power balance, and calibrates voltage, equipment and thermal bounds from the operating states. Gurobi solves the control subproblem on these AC states and returns a feasible whole-network schedule. Global optimality remains open. Voltage, angle, base generation, regulation, shunt and optional reactive generation accept ordinary numeric arrays or shape-tagged, compressed little-endian float64 arrays. The base case comes first, followed by outage identifiers in lexicographic order. Buses are indexed by ascending numeric ID. The independent checker replays every bus balance, complex line and transformer flow, equipment limit, outage response, cost and penalty.
