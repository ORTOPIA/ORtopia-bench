# String stability under general topologies for CAVs: A coupled sliding surface-based distributed TMPC approach

**English** · [简体中文](README.md#chinese)

**P0482** · Road Planning and Vehicle Control

Distributed tube predictive control of connected platoons

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

Each follower receives upstream plans, selects acceleration within tightened state and input bounds, and shares an assumed trajectory downstream. It applies the first planned input with state feedback.
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

[LaTeX source](mathematical_model.tex)

![Mathematical model 1/4](assets/mathematical_model/page-01.svg)

![Mathematical model 2/4](assets/mathematical_model/page-02.svg)

![Mathematical model 3/4](assets/mathematical_model/page-03.svg)

![Mathematical model 4/4](assets/mathematical_model/page-04.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario and model scope

## The control problem

On a flat, straight road, each follower plans its acceleration using the position and velocity trajectories announced by its in-neighbors. Its desired gap depends on its own speed and time headway. The communication graph is directed and acyclic, with a spanning tree rooted at the virtual leader. The paper neglects delays, packet losses and communication failures. It describes spacing regulation, leader tracking and string stability as control objectives.

At each update, one follower chooses a full sequence of nominal accelerations. Its current nominal state, recorded spacing errors and received trajectories are fixed during this choice. The follower pays for three quantities at each input stage: departure from the coupled sliding surface, acceleration effort and deviation from its own announced state trajectory. Each charge is an unsquared weighted norm. The predicted nominal state follows Euler dynamics and must satisfy the tube-tightened state domain through the terminal point. The input must satisfy the tightened input domain at every input stage. At the endpoint the follower's sliding value must match the scaled assumed sliding value of its nearest in-neighbor. A nonzero terminal spacing error can satisfy this condition.

The printed input tightening subtracts both the feedback image of the deviation tube and a coefficient times the disturbance interval, in the sense of Pontryagin difference. The paper leaves the second coefficient undefined. Its actual control law adds state-deviation feedback to the first planned input. For a general disturbance interval containing nonzero values, reconstructing the tightening requires the missing coefficient or its exact set image.

## The finite drives

The frozen records cover one follower receiving from a constant-speed leader. The disturbance interval contains only zero, so its image is exactly the zero singleton for any compatible coefficient. At every sample the follower computes its actual acceleration and holds that value until the next sample. The actual position therefore includes the half-acceleration-times-squared-period displacement. Nominal prediction and nominal state advancement both retain the paper's Euler position update.

After each solve, the controller shifts the solution and constructs a virtual acceleration from the old assumed terminal states. The drives use displayed equations (16)–(17) to advance the old assumed endpoint. Algorithm 1 prints a different terminal branch using the next update's penultimate assumed state and last optimal input. The two branches copy the same solution into announced indices 0 through H−1, which are the indices used by the next local objective. Their announcements can differ at index H. In these drives that endpoint can affect subsequent virtual accelerations and terminal messages.

The original snapshots covered one horizon. At positive travel speed their fixed road bounds made subsequent horizons infeasible. The repaired generator first constructs a moving witness twice the horizon length, then fixes one physical envelope for the drive and enlarges the deviation tube for the held actual plant. It retains the seeds, prediction lengths, topology, initial states, primitive speeds and weights. The witness provides a basis for choosing bounds. The controller plans afresh at every sample.

Check the applied control, physical trajectory and neighbor messages at every update. For the individual conic planning objective at that update, give a feasible upper bound and a lower bound over all allowable plans. The recorded physical trajectory uses floating-point arithmetic. The bounds address finite local planning windows; claims about infinite-horizon string stability require separate evidence.

<!-- benchmark:scenario-summary:end -->

## Inputs and results

The solver uses Gurobi through `gurobipy`. The independent conic checker uses `clarabel`, `numpy` and `scipy`.

[Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.en.md)

The shared [submission template](solution_template.json) uses the following decision fields. `instance_id`, `status`, `steps`, `results`, `actual_final`, `nominal_final`, `terminal_own_message`, `objective`

[Solver source](solver_code/source/05_solver.py) · [Generator source](solver_code/source/04_instance_generator.py) · [Mathematical checker](solver_code/source/publication_check.py) · [Source manifest](solver_code/source_manifest.json)

Finite H-sample closed-loop replay; independently bounded optimum for each local sampled conic controller window and physical/nominal tube, without a joint trajectory objective.

For a template submission, put the solver’s native result object inside `decisions`, including any case-specific policy or certificate fields. The instance hash identifies the exact input file.

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

A follower recovers from a perturbation during cruise. The original feedback law acts on measured position and speed, with a longitudinal input at every stage. Gurobi verifies the control-horizon lower bound, and the public checker verifies the dynamics, input bounds, endpoint and all rolling-window optima. The direct decision counts for I001, I002 and I003 are at least 1,000,000, 1,000,100 and 1,000,200, respectively.

<!-- benchmark:paper-citation:start -->
## Paper reference

Xuan Wang, Hongmao Qin, Yougang Bian, Dezong Zhao, Nan Zheng (2025). String stability under general topologies for CAVs: A coupled sliding surface-based distributed TMPC approach. *Transportation Research Part E: Logistics and Transportation Review*. [DOI](https://doi.org/10.1016/j.tre.2024.103937) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->
