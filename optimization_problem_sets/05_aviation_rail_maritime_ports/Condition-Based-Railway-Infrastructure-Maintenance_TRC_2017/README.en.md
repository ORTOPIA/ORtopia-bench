# Multi-level condition-based maintenance planning for railway infrastructures – A scenario-based chance-constrained approach

**English** · [简体中文](README.md#chinese)

**P0478** · Aviation, Railways and Maritime Ports

Strategic and operational maintenance of railway components

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

Track inspections inform strategic intervention timing, track possession windows, and machine work segments. These decisions are coordinated across levels using crew capacity, deterioration scenarios, and inspection feedback.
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

A railway infrastructure manager must decide which components to maintain, when to take possession of the track, and which stretches a machine can treat during each possession. Inspections give a position and a severity for each basic unit of track. A larger severity means worse condition. Component-level forecasts support the maintenance decision, while the individual unit measurements determine where the machine works.

At each planning step, the manager chooses intervention times to minimize expected future condition deviation and maintenance expenditure. The plan must satisfy a joint reliability requirement over the prediction horizon and respect the timing rules. Only interventions due now trigger track access. For each such intervention type, the possession planner buys enough productive time at the applicable disruption rates, allowing for setup. Within each active possession, the machine planner chooses separated stretches that cover severe eligible units and fit the time available for working, switching and travel. If the value of the work left over justifies additional time, the planner revises the possession request. The units actually covered receive treatment. Their new measurements, together with those of untreated units, determine the next component-level plan.

Each synthetic case covers two days of strategic planning, possession allocation, machine operation and feedback. Assess each decision at its realized stage inputs. The Eindhoven–Weert application reported in the paper has its own data.

<!-- benchmark:scenario-summary:end -->

## Inputs and results

[Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.en.md)

The shared [submission template](solution_template.json) uses the following decision fields. `instance_id`, `status`, `days`, `completed_days`, `lower_call_count`

[Solver source](solver_code/source/05_solver.py) · [Generator source](solver_code/source/04_instance_generator.py) · [Mathematical checker](solver_code/source/publication_check.py) · [Source manifest](solver_code/source_manifest.json)

Source high-level policies certified by independent meet-in-the-middle enumeration, with possession, cluster and feedback checks on both days.

For a template submission, put the solver’s native result object inside `decisions`, including any case-specific policy or certificate fields. The instance hash identifies the exact input file.

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```


A continuous rail line has 1,000,000, 1,000,001 or 1,000,002 components. Each has a six-step forecast under two persistent deterioration modes. The initial maintenance selection shares three crew slots and one system-wide chance constraint. The solver checks the strategic selection, field work and evolving condition. The direct decision counts for I001, I002 and I003 are at least 1,000,000, 1,000,001 and 1,000,002, respectively.

<!-- benchmark:paper-citation:start -->
## Paper reference

Zhou Su, Ali Jamshidi, Alfredo Núñez, Simone Baldi, Bart De Schutter (2017). Multi-level condition-based maintenance planning for railway infrastructures – A scenario-based chance-constrained approach. *Transportation Research Part C: Emerging Technologies*. [DOI](https://doi.org/10.1016/j.trc.2017.08.018) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->
