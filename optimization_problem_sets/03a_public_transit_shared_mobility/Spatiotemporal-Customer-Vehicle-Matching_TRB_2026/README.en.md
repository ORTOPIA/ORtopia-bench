# Dynamic random bipartite matching under spatiotemporal heterogeneity

[简体中文](README.md) · [English](README.en.md)

<a id="english"></a>

**P0500** · Public Transit and Shared Mobility

Pooling intervals and spatial matching radii for customers and vehicles

## Business setting

A mobility operator periodically matches customers requesting service with available vehicles. A longer pooling interval gives the operator more opportunities to find a match, while customers wait longer for the next matching decision. The operator chooses one pooling interval for the entire region and a separate maximum matching radius for demand originating in each zone. A vehicle may serve a customer across a zone boundary if the pair is within the customer's cutoff.

<!-- scenario-figure:start -->
![Pooling intervals and spatial matching radii for customers and vehicles](assets/scene_en.png)

Pooling intervals and spatial matching radii for customers and vehicles
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

[LaTeX source](mathematical_model.tex)

![Mathematical model 1/4](assets/mathematical_model/page-01.svg)

![Mathematical model 2/4](assets/mathematical_model/page-02.svg)

![Mathematical model 3/4](assets/mathematical_model/page-03.svg)

![Mathematical model 4/4](assets/mathematical_model/page-04.svg)

<!-- benchmark:compiled-math:end -->

## Statements and reference solutions

[Symbolic statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Full model description](problem_description/model_details.md)

Cost of the continuous matching policy.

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

At a zone/time, integer-scaled demand-density derivative, arrival rate and evaluated matching outflow; the outflow represents the full common ratio in (36).
[Source formula](mathematical_model.tex#L45-L46) · [Row and witnesses](lean/Standard.lean)

Introduce the common zonal match-flow field in both density equations, or eliminate it again, preserving the control, state trajectories and terminal-plus-integral cost.

Both sides use identical defined matching, distance, differentiation, integration and summation operators. Undefined endpoint conventions and equivalence to microscopic random matching lie outside this proof.

[L7–13](mathematical_model.tex#L7-L13), [L18–29](mathematical_model.tex#L18-L29), [L31–48](mathematical_model.tex#L31-L48) · [Reformulation](lean/ReformulationCheck.lean) · [Equivalence judgement](lean/Judgement.lean)

From the repository root:
~~~sh
python lean/check.py --problem P0500
~~~

<!-- benchmark:paper-citation:start -->
## Paper reference

Shiyu Shen, Yanfeng Ouyang (2026). Dynamic random bipartite matching under spatiotemporal heterogeneity. *Transportation Research Part B: Methodological*. [DOI](https://doi.org/10.1016/j.trb.2026.103498) · [PDF](paper.pdf)
<!-- benchmark:paper-citation:end -->


<!-- empirical-data-new20-v1 -->
## Empirical case

[Inspect observed inputs, assumptions, solution and independent verification](empirical_data/empirical_01/README.md)
