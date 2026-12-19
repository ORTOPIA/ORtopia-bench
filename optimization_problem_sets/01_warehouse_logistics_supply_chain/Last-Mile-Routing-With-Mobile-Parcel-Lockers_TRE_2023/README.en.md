# Route Planning for Last-Mile Deliveries Using Mobile Parcel Lockers: A Hybrid Q-Learning Network Approach

**English** · [简体中文](README.md#chinese)

**P0494** · Warehousing, Logistics and Supply Chains

Time-feasible routes and stops for mobile parcel lockers

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

Customers collect parcels at accessible stops. The dispatcher chooses stops, assigns mobile lockers and schedules depot returns, balancing vehicle, travel and time-window costs.
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

[LaTeX source](mathematical_model.tex)

![Mathematical model 1/2](assets/mathematical_model/page-01.svg)

![Mathematical model 2/2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario and model scope

In both scenarios, the operator first chooses the fewest parking sites that meet customers’ walking limits and the locker service radius. Among clusterings with that many sites, it minimizes the sum of squared walking distances. It then intersects customer and parking windows and divides the resulting availability into service tasks. On the released instances this gives one task per site. Dispatch uses those fixed sites and the parcel quantity supplied for each task.

Serving 24 customers with one compartment per locker (`large_02`). The dispatcher can draw from six lockers, subject to the fleet limit. The released input assigns one parcel to each of three tasks, replacing the old zero quantities. A locker can therefore serve just one task per round. The dispatcher must decide whether to pay to activate additional lockers or send one locker back to the depot between visits. The case weights each used locker’s fixed charge by 4, the cost of every directed leg by 2, and each task’s early or late service-start deviation by 2.

Scheduling the only available locker (`large_03`). For 16 customers, the dispatcher has locker 1 with capacity 16. The decisions are the order of site visits, when to start service, and where in the sequence to return for another load. The locker starts at the depot at time zero, can wait, completes service before traveling, and can begin another round only after it reaches the depot. Its final return also incurs travel cost. The weights are 4 for activation, 3 for directed travel cost, and 5 for service-start deviation.

<!-- benchmark:scenario-summary:end -->

## Inputs and results

[Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.en.md)

The shared [submission template](solution_template.json) uses the following decision fields. `instance_id`, `status`, `input_sha256`, `location_and_tasks`, `location_certificate`, `objective`, `ticks_per_minute`, `horizon_ticks`, `reachable_task_subsets`, `timing_frontiers`, `transitions`, `routes`

[Solver source](solver_code/source/05_solver.py) · [Generator source](solver_code/source/04_instance_generator.py) · [Mathematical checker](solver_code/source/publication_check.py) · [Source manifest](solver_code/source_manifest.json)

The approved model uses visit-specific clocks, directed travel costs, per-round cargo capacity, and a penalty on each served task’s actual start. The checker independently derives minimum covering sites and task windows, replays submitted visits, loads and costs, and cross-checks the exact dynamic-program optimum with an independently implemented continuous-time Gurobi MILP.

Runtime requirements include numpy, gurobipy

Install this problem’s dependencies with `python -m pip install -r solver_code/source/requirements.txt`.

For a template submission, put the solver’s native result object inside `decisions`, including any case-specific policy or certificate fields. The instance hash identifies the exact input file.

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```


The three large instances place 501, 503 and 505 parking sites on one road, with two customers at each site. Two mobile parcel locker vehicles share a depot. Their routes accommodate reloads, capacity, service windows and fixed vehicle costs. Counting each vehicle, ordered distinct site pair and direct or depot-reload option gives at least 1,002,000, 1,010,024 and 1,018,080 route variables, respectively, and one temporal implication per variable. A chronological dynamic program builds the route. The independent checker replays visits, loads and timing and derives the optimal value from necessary road crossings.

<!-- benchmark:paper-citation:start -->
## Paper reference

Liu, Ye, Escribano-Macias, Feng (2023). Route Planning for Last-Mile Deliveries Using Mobile Parcel Lockers: A Hybrid Q-Learning Network Approach. *Transportation Research Part E*. [DOI](https://doi.org/10.1016/j.tre.2023.103234) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->
