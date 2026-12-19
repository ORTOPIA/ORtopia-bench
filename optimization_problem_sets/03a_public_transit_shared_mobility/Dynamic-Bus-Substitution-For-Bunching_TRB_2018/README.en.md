# Dynamic bus substitution strategy for bunching intervention

[简体中文](README.md) · [English](README.en.md)

<a id="english"></a>

**P0502** · Public Transit and Shared Mobility

Standby bus substitutions to reduce bunching

## Business setting

A transit agency operates a bidirectional loop with two diametrically opposite termini. The model follows services in one direction. A bus delayed by traffic can face a larger gap to its predecessor. More passengers accumulate in that gap, and the extra boarding time can delay the bus further. The agency can intervene by sending a standby bus to the scheduled position of an early or late service.

<!-- scenario-figure:start -->
![Standby bus substitutions to reduce bunching](assets/scene_en.png)

Standby bus substitutions to reduce bunching
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

[LaTeX source](mathematical_model.tex)

![Mathematical model 1/5](assets/mathematical_model/page-01.svg)

![Mathematical model 2/5](assets/mathematical_model/page-02.svg)

![Mathematical model 3/5](assets/mathematical_model/page-03.svg)

![Mathematical model 4/5](assets/mathematical_model/page-04.svg)

![Mathematical model 5/5](assets/mathematical_model/page-05.svg)

<!-- benchmark:compiled-math:end -->

## Statements and reference solutions

[Symbolic statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Full model description](problem_description/model_details.md)

Four-hour mean dispatch cost and 95% statistical interval.

The ten benchmark IDs share seven physical configurations. Each four-hour cost is the fitted policy’s mean over 64 independent held-out paths. The 95% interval measures sampling uncertainty for that policy and parameter configuration. Each case contains `fitted_policy.json` and `divergence_certificate.json`, which proves divergence of the undiscounted infinite-horizon cost in (20) under the stated conditions.

[Browse the ten inputs, policies and evaluations](data_instances/README.en.md)

## Reproduction and checking

[Instance generator](generator.py) · [Solver](solver_code/solver.py) · [Checker](solver_code/check_feasibility.py) · [Submission template](solution_template.json)

Run from this problem directory. The checker recomputes the registered policy and its evaluation.

```shell
python -m pip install -r solver_code/requirements.txt
python generator.py --case small_01 --output regenerated
python solver_code/solver.py --instance-file data_instances/small/I001/instance.json --output reproduced/solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution reproduced/solution.json
```

## Lean verification

One standby vehicle, integer remaining-time ticks and nonnegative epoch duration; the binary flag encodes availability in (26)–(28).
[Source formula](mathematical_model.tex#L37-L42) · [Row and witnesses](lean/Standard.lean)

Eliminate the explicit post-substitution spare location using (23). The same dispatch and shock outcomes retain deviation, remaining time, position and one-step Bellman cost.

Uses the printed zero-position convention for an unassigned spare. Between-epoch paths, costs and expectation are fixed. The result does not address simulation error or finiteness of the infinite-horizon cost.

[L19–48](mathematical_model.tex#L19-L48), [L182–202](mathematical_model.tex#L182-L202) · [Reformulation](lean/ReformulationCheck.lean) · [Equivalence judgement](lean/Judgement.lean)

From the repository root:
~~~sh
python lean/check.py --problem P0502
~~~

<!-- benchmark:paper-citation:start -->
## Paper reference

Antoine Petit, Yanfeng Ouyang, Chao Lei (2018). Dynamic bus substitution strategy for bunching intervention. *Transportation Research Part B: Methodological*. [DOI](https://doi.org/10.1016/j.trb.2018.06.001) · [PDF](paper.pdf)
<!-- benchmark:paper-citation:end -->


<!-- empirical-data-new20-v1 -->
## Empirical case

[Inspect observed inputs, assumptions, solution and independent verification](empirical_data/empirical_01/README.md)
