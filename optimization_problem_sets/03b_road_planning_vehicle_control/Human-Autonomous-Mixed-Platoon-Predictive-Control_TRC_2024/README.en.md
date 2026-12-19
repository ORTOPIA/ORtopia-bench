# Learning-based modeling of human-autonomous vehicle interaction for improved safety in mixed-vehicle platooning control

**English** · [简体中文](README.md#chinese)

**P0479** · Road Planning and Vehicle Control

Predictive control of mixed human and automated platoons

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

The controller chooses each automated vehicle’s acceleration to track the lead vehicle’s speed reference and coordinate following. Greater uncertainty about the human-driven tail vehicle’s position increases the required safety margin.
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

<!-- benchmark:scenario-summary:start -->
## Scenario and model scope

At sample k, a controller plans one longitudinal acceleration sequence for each autonomous vehicle (AV) in a platoon. AVs are numbered 1 through N_a from front to rear. AV 1 follows a speed reference, each following AV seeks to match its immediate predecessor’s speed, and one human-driven vehicle (HV) follows AV N_a. The controller minimizes the weighted sum of three costs: squared acceleration for every AV, squared leader reference error, and squared speed differences between adjacent AVs. The first acceleration vector is the current MPC action.

Each interval lasts T seconds. The update uses N control intervals and N+1 state snapshots, including the observation at k. It charges acceleration from k through k+N−1 and evaluates both speed costs from k+1 through k+N. AV positions and speeds start at their measured values. The controller also has the current HV position and speed and four earlier speed observations for both the HV and the last AV, at k−4 through k−1. A four-lag autoregressive model with the last AV as its external input predicts nominal HV speed. On interval i, a full Gaussian process (GP) uses the nominal HV and last-AV speeds at i−1 to predict the error in that speed. Its posterior mean corrects the distance traveled, and its posterior variance contributes T² times that variance to the HV position variance, starting on the first interval.

At every snapshot, adjacent AVs must maintain the prescribed gap. The last AV must stay ahead of the predicted HV position mean by that gap plus a normal quantile times the HV position standard deviation. The initial HV position mean is the measured position and its variance is zero, so the initial required gap is exactly the prescribed distance. AV speed limits apply at every snapshot and acceleration limits on every interval.

In the synthetic small_01 case, 17 stationary AVs occupy positions from 0 to −384 m at sample 100. The HV is at −408 m. Each initial gap is 24 m, and the required gap is 20 m. Six quarter-second intervals give seven snapshots through sample 106. The first GP query uses the observed speed pair at sample 99. The published v1 (19a) and v2 (17a) include one further speed cost for both the leader and its followers, at k+N+1, without specifying how that speed is reached. The approved horizon adopts the author code’s array dimensions and leaves the seventh future reference inactive. The supplied exact global-optimality results cover the ten verified synthetic inputs for this horizon.

<!-- benchmark:scenario-summary:end -->

## Inputs and results

[Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.en.md)

The shared [submission template](solution_template.json) uses the following decision fields. `instance_id`, `status`, `formulation`, `exact_lower_bound`, `objective_value`, `global_optimum_proved`, `exact_positive_convex_pivots`, `convex_stationarity_coordinates`, `horizon`, `fleet`, `training_rows`, `stages`, `posterior`, `gp_checks`, `input_sha256`

[Solver source](solver_code/source/05_solver.py) · [Generator source](solver_code/source/04_instance_generator.py) · [Mathematical checker](solver_code/source/publication_check.py) · [Source manifest](solver_code/source_manifest.json)

The approved horizon has N control intervals and N+1 physical states. Each future state receives the paper’s tracking and synchronization costs through k+N. For the ten released inputs, exact stationary accelerations attain a convex lower bound. An independent replay verifies all AV/HV dynamics, controls, lagged GP queries, posterior variance, chance spacing, and the objective.

The checker uses NumPy. The large-instance solver also uses SciPy to factor the same finite-horizon tracking equations. It reports a feasible objective with a certified absolute error bound.

Install this problem’s dependencies with `python -m pip install -r solver_code/source/requirements.txt`.

For a template submission, put the solver’s native result object inside `decisions`, including any case-specific policy or certificate fields. The instance hash identifies the exact input file.

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

<!-- benchmark:paper-citation:start -->
## Paper reference

Jie Wang, Yash Vardhan Pant, Zhihao Jiang (2024). Learning-based modeling of human-autonomous vehicle interaction for improved safety in mixed-vehicle platooning control. *Transportation Research Part C: Emerging Technologies*. [DOI](https://doi.org/10.1016/j.trc.2024.104600) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->
