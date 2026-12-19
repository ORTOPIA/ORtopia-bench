# Robust Nonlinear Data-Driven Predictive Control for Mixed Vehicle Platoons via Koopman Operator and Reachability Analysis

**English** · [简体中文](README.md#chinese)

**P0480** · Road Planning and Vehicle Control

Single-horizon interval predictive control for a mixed platoon

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

The external lead vehicle’s speed acts as a disturbance. Historical gap and speed data bound the reachable states. The controller plans acceleration for the one controlled vehicle and applies the first step.
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

[LaTeX source](mathematical_model.tex)

![Mathematical model 1/6](assets/mathematical_model/page-01.svg)

![Mathematical model 2/6](assets/mathematical_model/page-02.svg)

![Mathematical model 3/6](assets/mathematical_model/page-03.svg)

![Mathematical model 4/6](assets/mathematical_model/page-04.svg)

![Mathematical model 5/6](assets/mathematical_model/page-05.svg)

![Mathematical model 6/6](assets/mathematical_model/page-06.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario and model scope

A cloud controller can send a longitudinal acceleration command to one vehicle. That vehicle is connected and automated, follows a head vehicle, and leads a line of human-driven vehicles. The controller receives two measurements for each platoon vehicle, in order from front to rear. The first is the signed spacing, calculated as the immediate predecessor’s longitudinal position minus the vehicle’s own position. The second is the vehicle’s speed. The head vehicle is outside the platoon. Its measured speed supplies the external disturbance.

## What the controller must decide

At the current measurement time, the controller plans a signed acceleration for every step of a finite horizon and selects a complete predicted physical state at the end of every step. It minimizes the sum, over all steps, of weighted squared spacing errors, speed errors and accelerations. Each vehicle has its own spacing and speed targets, held fixed for this horizon. Spacing and speed have separate weights. Moving one vehicle toward the rear multiplies both tracking weights by the same factor, greater than zero and at most one. All vehicles share one allowable spacing deviation and one allowable speed deviation.

## How uncertainty changes the decision

Offline, persistently exciting histories of specified accelerations, head speeds and additive control-channel perturbations are paired with measured platoon states. Physical noise is bounded and unobserved. An encoder retains the measured coordinates and appends features that help represent nonlinear behavior. Successive samples and bounded error histories determine two sets of matrices. One advances the lifted state. The other projects it back to spacings and speeds. Those sets, the encoder and the error bounds are fixed before planning begins.

The measured state supplies both the starting physical state and its one-point reachable set. The paper leaves the lifted starting set implicit. On the supplied inputs, applying the fixed encoder to the measurement gives its unique lifted starting point. At each step the controller holds the proposed signed command at **one value**. It propagates every combination of previous lifted point, head speed, control-channel perturbation, prediction matrix and lifted error. The head-speed interval is centered on the current reading and the perturbation interval on zero. Their respective magnitude bounds supply the radii. The controller then projects every possible new lifted point with every allowed projection matrix and projection error. The new lifted set carries the uncertainty into the next step.

For each physical coordinate, subtracting its interval halfwidth from its signed center gives the lower endpoint. Adding the halfwidth gives the upper endpoint. At every step the whole box must fit within the target deviations, the state chosen for tracking must lie between both endpoints in every coordinate, and the acceleration must respect both signed limits. Thus a command can make a target attainable in the optimization by moving or widening an interval, but widening the interval also uses up the allowable deviation.

## A one-step decision

The three small inputs have one automated vehicle, 16 human-driven followers and a three-step horizon. The four medium inputs and three large inputs have one automated vehicle and two human-driven followers, with two and three prediction steps respectively. Their supplied encoder adds the absolute value of the first spacing. Their data give exact propagated boxes after the prediction and projection errors are added. The first-spacing center moves by two thirds of the **signed** command. The command’s magnitude affects the current and later widths.

For each input, return the horizon controls and states, the first control, its stage costs and a global lower bound. The online controller applies the first control and then measures the state again. The supplied record covers one horizon optimization.

<!-- benchmark:scenario-summary:end -->

## Inputs and results

Solve the finite-horizon problem in equation (50) using the Koopman lifting, the matrix sets from offline identification, and their propagated state intervals. For the synthetic benchmark I001 the independent verifier obtained an objective and a global lower bound of 18. The JRC hybrid case uses measured initial conditions, empirical feature calibration and a synthetic offline identification record. Its original-model feasible cost is 194.623394584 and its global lower bound is 181.274113543. [Hybrid instance and verification](empirical_data/P0480-JRC-HYBRID-RNDDPC/README.md) [I001 solution](data_instances/small/I001/solution.json) · [Independent verification](data_instances/small/I001/original-model-verification.json)

[Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.en.md)

The shared [submission template](solution_template.json) uses the following decision fields. `u`, `x`, `objective`, `feasible`, `first_input`, `stage_trace`, `sum_weighted_squared_interval_distances`, `status`, `control_set_in_50b`, `certificate`, `active_set_search_trace`, `singleton_saturated_bound_check`, `instance_id`, `online_time_k`, `dimensions`, `initial_physical_set`, `derived_initial_lifted_set`, `reference_each_stage`, `Q_diagonal`, `input_weight`, `admissible_state_lower`, `admissible_state_upper`, `offline_construction`, `historical_whole_U_variant`, `scale_status`, `rational_encoding`

[Solver source](solver_code/source/05_solver.py) · [Generator source](solver_code/source/04_instance_generator.py) · [Mathematical checker](solver_code/source/publication_check.py) · [Source manifest](solver_code/source_manifest.json)

The control singleton in equation (50b) propagates each reachable set. The checker verifies state containment, the horizon cost, and a matching global lower bound; only the first control is applied online.

Runtime requirements include Python 3.10+ (standard library)

For a template submission, put the solver’s native result object inside `decisions`, including any case-specific policy or certificate fields. The instance hash identifies the exact input file.

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

One two-period robust prediction controls a single mixed platoon. Each vehicle contributes a spacing and a velocity; all share one control sequence and one data-driven reachable set. The lossless offline encoding gives coordinate j the values +1 and −1 at zero-based times 4j+1 and 4j+3. The three input channels have independent terminal pulses, which give the joint Hankel full row rank. The physical and latent data rows are mutually orthogonal with squared norm 2. The control row has squared norm 3 and the two exogenous rows have squared norm 1. The original identification therefore gives first-component control gain 2/3 and projects all physical coordinates. The full native convex QP retains each coordinate and every original containment and membership inequality. The original active-set certificate supplies an independent exact rational lower bound on the objective.

<!-- benchmark:paper-citation:start -->
## Paper reference

Shuai Li, Jiawei Wang, Kaidi Yang, Qing Xu, Jianqiang Wang, Keqiang Li (2026). Robust Nonlinear Data-Driven Predictive Control for Mixed Vehicle Platoons via Koopman Operator and Reachability Analysis. *Transportation Research Part C: Emerging Technologies*. [DOI](https://doi.org/10.1016/j.trc.2025.105410) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->
