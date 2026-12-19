# Online predictive connected and automated eco-driving on signalized arterials considering traffic control devices and road geometry constraints under uncertain traffic conditions

**English** · [简体中文](README.md#chinese)

**P0477** · Road Planning and Vehicle Control

Predictive eco-driving on a signalized arterial

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

A connected following vehicle uses signal timing and information on the lead vehicle to plan its acceleration. The eco-driving plan accounts for uncertain future lead-vehicle positions, safe spacing, and driving limits.
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

[LaTeX source](mathematical_model.tex)

![Mathematical model 1/5](assets/mathematical_model/page-01.svg)

![Mathematical model 2/5](assets/mathematical_model/page-02.svg)

![Mathematical model 3/5](assets/mathematical_model/page-03.svg)

![Mathematical model 4/5](assets/mathematical_model/page-04.svg)

![Mathematical model 5/5](assets/mathematical_model/page-05.svg)

The [compilable LaTeX](assets/mathematical_model/compilable_model.tex) adjusts row delimiters for typesetting. The linked source above preserves the reviewed formula file.

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario and model scope

A vehicle with Level 2 path-following automation approaches a signal behind another vehicle. Its controller knows the route and road geometry, observes its own rear-bumper position and speed, receives preceding-vehicle information through V2V communication, and receives signal timing through V2I communication. The paper assumes these messages arrive within communication range without delay or loss. The future motion of the preceding vehicle is uncertain. A separate eco-driving policy supplies reference trajectories for the predicted driving conditions.

At control step k, the controller chooses an acceleration for each prediction stage from k through T = k + PH(k). It plans around two distances. During the supplied red interval, its position must leave the jam-spacing clearance behind the predicted preceding vehicle. At every stage it must also leave room for the minimum time headway at its own speed. Each clearance includes an uncertainty allowance computed from the corresponding predicted position variance. Acceleration has lower and upper bounds, and speed has an upper limit. The acceleration at T determines one further state at T+1. The first acceleration is the command available for the current MPC update.

The planning criterion comes from tracking the preceding vehicle and the eco-driving reference under uncertain joint driving states, with an acceleration term in the underlying cost. The executable model minimizes the paper’s final relaxed moment-dual objective. Its state and acceleration lifts can both be zero, even along a moving trajectory. This matters when interpreting its cost as an eco-driving criterion. The published cross term also has incompatible dimensions. Expanding the two tracking residuals specifies how the two-component vehicle state enters the corrected four-component column, including at T.

In small_01, the observed position and speed are (22, 9) at k = 10. With PH(k) = 14, the controller plans 15 accelerations at stages 10 through 24. The red interval [33/2, 18] requires red-light clearance at stages 17 and 18. Headway clearance applies at every stage, and the final acceleration produces state 25.

<!-- benchmark:scenario-summary:end -->

## Inputs and results

[Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.en.md)

The shared [submission template](solution_template.json) uses the following decision fields. `input_sha256`, `case`, `stages`, `model`, `global_optimum_proved`, `free_control_indices_zero_based`, `lower_bound_control_indices_zero_based`, `upper_bound_control_indices_zero_based`, `terminal_control`, `root_center_decimal_rationals`, `root_box_radius`, `rigorous_local_contraction_bound`, `rigorous_center_newton_bound`, `minimum_secondary_ellipsoid_margin`, `objective_interval`, `exact_definition`, `attained_primal`, `lower_proof`, `root_validation`, `instance_id`, `status`, `native_instance_id`, `selected_model`, `verified_objective_bounds`

[Solver source](solver_code/source/05_solver.py) · [Generator source](solver_code/source/04_instance_generator.py) · [Mathematical checker](solver_code/source/publication_check.py) · [Source manifest](solver_code/source_manifest.json)

The released relaxation reconstructs the cross block in the paper’s final SDP from the Eq. (40) squared residual. For each submitted active set and isolated root, the checker rebuilds stage moments, five PSD blocks per stage, red/headway clearance and all bound signs. It encloses the objective with outward interval arithmetic and propagates the submitted bounded terminal control to its successor.

Runtime requirements include clarabel, numpy, scipy, sympy, mpmath

Install this problem’s dependencies with `python -m pip install -r solver_code/source/requirements.txt`.

For a template submission, put the solver’s native result object inside `decisions`, including any case-specific policy or certificate fields. The instance hash identifies the exact input file.

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

One vehicle traverses a signalized arterial on a 1/1024-second grid. Acceleration is chosen at each stage and determines subsequent speed and position. The solver evaluates the robust moment constraints through exact support functions and verifies optimality, headway and signal clearance over the whole horizon. The direct decision counts for I001, I002 and I003 are at least 1,000,000, 1,000,001 and 1,000,002, respectively.

<!-- benchmark:paper-citation:start -->
## Paper reference

Shuaidong Zhao, Kuilin Zhang (2021). Online predictive connected and automated eco-driving on signalized arterials considering traffic control devices and road geometry constraints under uncertain traffic conditions. *Transportation Research Part B: Methodological*. [DOI](https://doi.org/10.1016/j.trb.2020.12.009) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->
