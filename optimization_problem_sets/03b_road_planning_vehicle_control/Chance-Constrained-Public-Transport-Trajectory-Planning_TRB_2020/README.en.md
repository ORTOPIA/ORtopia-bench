# Public transport trajectory planning with probabilistic guarantees

**English** · [简体中文](README.md#chinese)

**P0476** · Road Planning and Vehicle Control

Probabilistic bus speed planning between stops

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

As a bus approaches a signalized junction, measured position and speed and an uncertain traffic queue inform a planned sequence of desired speeds to the next stop. The plan accounts for timetable tracking and chance constraints.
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

A bus is approaching its next stop on an arterial it shares with other traffic. The signal timings are known, but the number of vehicles arriving at a light is random, so the back of the queue can occupy different positions at the same instant. The driver needs a desired speed now. Starting from the measured speed and position, the controller predicts at two-second intervals and balances timetable position error against desired speed. A predicted position inside a retained jam region requires zero actual speed. A position inside a retained discharge region requires the critical traffic speed. At the last prediction the bus must be at rest with an absolute position error strictly below tolerance. The controller applies the first command and plans again from the next measurement. Physical PDF p. 10, Eqs. (22)–(23), p. 11, Eqs. (24)–(28), and pp. 12–13, Eqs. (29)–(38).

In the published experiment, the next stop is 500 m away and due in 70 s, giving 35 predictions. The three lights are at 220, 370 and 470 m, each with a mean arrival rate of 550 vehicles per hour. The paper reports 1000 Monte Carlo runs. The ten frozen synthetic benchmarks instead supply one light, two possible vehicle counts per cycle, and horizons of 100 steps for small cases, 20 for medium cases and 40 for large cases. The queue-tail comparison in Eq. (31) reverses the one in Eq. (30). Use the labels, inequality directions and open endpoints of Eqs. (29)–(30) for a single prediction horizon per input. The published experiment is on physical PDF p. 14, Table 2, Fig. 7 and §5.1.

<!-- benchmark:scenario-summary:end -->

## Inputs and results

[Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.en.md)

The shared [submission template](solution_template.json) uses the following decision fields. `instance_id`, `native_status`, `status`, `runtime_seconds`, `incumbents`, `native_model`, `objective_value`, `native_bound`, `desired_speed`, `positions`, `input_sha256`

[Solver source](solver_code/source/05_solver.py) · [Generator source](solver_code/source/04_instance_generator.py) · [Mathematical checker](solver_code/source/publication_check.py) · [Source manifest](solver_code/source_manifest.json)

For each released one-light update, the requests, reference positions and two count outcomes determine a convex lower-bound QP. A separate rational KKT reconstruction proves attainment after checking the original open terminal condition, speed bounds and jam/discharge implications at every sample under Eqs. (29)–(30).

Runtime requirements include gurobipy

Install this problem’s dependencies with `python -m pip install -r solver_code/source/requirements.txt`.

For a template submission, put the solver’s native result object inside `decisions`, including any case-specific policy or certificate fields. The instance hash identifies the exact input file.

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

Large instances solve the original trajectory QP over consecutive samples of one bus journey. Gurobi loads positions, desired velocities and transitions for all samples. The fixed-point trajectory is checked against the strict terminal window, both arrival counts and a certified objective bound. The large solver requires Gurobi, NumPy and SciPy.

<!-- benchmark:paper-citation:start -->
## Paper reference

Balázs Varga, Tamás Tettamanti, Balázs Kulcsár, Xiaobo Qu (2020). Public transport trajectory planning with probabilistic guarantees. *Transportation Research Part B: Methodological*. [DOI](https://doi.org/10.1016/j.trb.2020.06.005) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->
