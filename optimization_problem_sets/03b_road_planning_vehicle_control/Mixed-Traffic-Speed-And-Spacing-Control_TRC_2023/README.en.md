# Connected Automated Vehicle Acceleration and Spacing Planning in Mixed Traffic

**English** · [简体中文](README.md#chinese)

**P0442** · Road Planning and Vehicle Control

**Source paper:** Distributed data-driven predictive control for cooperatively smoothing mixed traffic flow

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete selected LaTeX model is compiled below, preserving its original language, notation, objective, constraints and source qualifications. The vector pages can be enlarged. [LaTeX source](mathematical_model.tex).

![Mathematical model, page 1 of 5 pages](assets/mathematical_model/page-01.svg)

![Mathematical model, page 2 of 5 pages](assets/mathematical_model/page-02.svg)

![Mathematical model, page 3 of 5 pages](assets/mathematical_model/page-03.svg)

![Mathematical model, page 4 of 5 pages](assets/mathematical_model/page-04.svg)

![Mathematical model, page 5 of 5 pages](assets/mathematical_model/page-05.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A traffic controller coordinates connected automated vehicles traveling among human-driven vehicles behind a leading vehicle. Recorded local driving data and current observations support acceleration and spacing plans for the upcoming prediction horizon. Neighboring vehicle groups must agree on shared speed predictions, while acceleration and actual gaps remain within specified limits. The objective balances deviations from desired speeds and gaps against acceleration effort and mismatch with noisy observations, producing a coordinated control plan for the current prediction horizon.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Wang, Jiawei; Lian, Yingzhao; Jiang, Yuning; Xu, Qing; Li, Keqiang; Jones, Colin N. (2023). Distributed data-driven predictive control for cooperatively smoothing mixed traffic flow. Transportation Research Part C: Emerging Technologies, 155, Article 104274. [DOI: 10.1016/j.trc.2023.104274](https://doi.org/10.1016/j.trc.2023.104274)

```bibtex
@article{P0442,
  author = {Wang, Jiawei and Lian, Yingzhao and Jiang, Yuning and Xu, Qing and Li, Keqiang and Jones, Colin N.},
  title = {{Distributed data-driven predictive control for cooperatively smoothing mixed traffic flow}},
  journal = {Transportation Research Part C: Emerging Technologies},
  year = {2023},
  volume = {155},
  pages = {104274},
  doi = {10.1016/j.trc.2023.104274},
  url = {https://doi.org/10.1016/j.trc.2023.104274}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trc.2023.104274) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trc.2023.104274) · [www.sciencedirect.com](https://www.sciencedirect.com/science/article/pii/S0968090X23002632)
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

Small instances I001, I002 and I003 contain 120 × 102, 120 × 102, 120 × 102 variables × constraints, respectively.

The complete decomposed formulation (50) retains all copy variables, inherited affine domains, neighbor coupling and input/spacing bounds. The objective uses the explicitly selected author-supported velocity weights and full horizon expansion. Dimensional problems in the printed cost and unavailable external proofs remain disclosed; literal equality to the malformed printed expression is not claimed.

The complete model above retains the source qualifications. Public inputs separate mathematical data from construction witnesses and generation-audit metadata. Reference results keep their actual solver status and objective. The checker recomputes model constraints and the submitted objective; it accepts other feasible solutions and does not certify global optimality from a status label.

**Source version:** The attached PDF is preprint arXiv:2210.13171v2 (April 28, 2023). The reference on this page identifies the corresponding published article; the modeled scope remains that of the attached source and the disclosures in this problem.

## Generate, solve and check

Run these commands from this problem directory. Generation does not run an optimizer unless `--solve` is specified. Install the dependencies used by the bundled source; optimization with Gurobi requires `gurobipy` and a valid license.

If independent quality checks explicitly reject a batch, the generator changes the seed for the whole batch, with at most 8 attempts. The manifest records `requested_seed`, `effective_seed` and rejection reasons; use `--max-generation-attempts 1` to use only the supplied seed. Public inputs are written only after all selected instances pass validation.

Install the runtime dependencies for this batch with the following command. Gurobi optimization also requires a valid license.

```shell
python -m pip install gurobipy numpy mpmath
```

```shell
python generator.py --output-dir generated --scale all --seed 20261117
python generator.py --output-dir generated_solved --scale small --seed 20261117 --solve
python generator.py --check --instance data_instances/small/I001/instance.json --solution data_instances/small/I001/solution.json --output check_report.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution data_instances/small/I001/solution.json --output check_report.json
```

<!-- benchmark:standard-submission:start -->
## Standard submissions

Standard submission: all ten instances of this problem share [solution_template.json](solution_template.json) in the problem directory. In a copy, enter the SHA-256 of the selected instance file and your own decisions. Remove the top-level `template` marker and save as `my_solution.json`. The evaluator can use the local checker or `tools/check_added_problems.py`. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->
