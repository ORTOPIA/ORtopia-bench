# A Dynamic Ridesharing Dispatch and Idle Vehicle Repositioning Strategy with Integrated Transit Transfers

**English** · [简体中文](README.md#chinese)

**P0495** · Public Transit and Shared Mobility

Ridesharing dispatch with transit transfers and empty-vehicle relocation

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

The dispatcher compares direct rides with rail-transfer options and repositions idle cars in response to demand. Passenger transfers and empty-vehicle movements serve different purposes.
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

A mobility operator receives ride requests while its fleet is already carrying passengers, collecting them, or moving to new waiting locations. For each request, the operator can offer a car for the whole journey, a car on each side of a scheduled train, or a car on one side of the train and a walk on the other. A station choice determines which train the passenger can catch. It can also create a future request for a car in another zone. This is the operating problem studied by Ma, Rasulkhani, Chow and Klein in *A Dynamic Ridesharing Dispatch and Idle Vehicle Repositioning Strategy with Integrated Transit Transfers*. [Paper](https://doi.org/10.1016/j.tre.2019.07.002)

At each request, dispatch policy P1 updates vehicle positions, searches nearby vehicles and evaluates feasible pickup and drop-off insertions. It accounts for the remaining duration of each vehicle’s tour, the effect on its passengers, and the expected cost of a train or walking leg. The benchmark screens station pairs within each transit mode by projected time to destination, then compares the retained mode offers by cost. For walk–train–ride, the operator books the car immediately and protects the passenger’s train-to-car connection. For ride–train–ride, it books the first car, estimates the second ride from current conditions and dispatches that ride when the passenger exits the train.

After a request triggers relocation policy P2, the operator chooses where idle cars should go and which zone should serve the demand from each origin zone. It minimizes demand-weighted access time plus relocation cost, subject to fleet availability and a queue-based service requirement. Three preceding observation periods supply demand rates, service rates and demand-weighted waiting locations. Pending train exits inform expected demand. A car moving to a waiting location can take a passenger en route. The next relocation decision counts it as available only after its movement or intervening service has finished.

The benchmark provides synthetic two-zone realizations of marked Poisson demand. Replay both the updated-minus-current insertion-cost convention and the reversed subtraction printed elsewhere in the paper. For each sign, evaluate both nonnegative and strictly positive integer relocation flows. Track ordinary passengers, transfers and any induced requests through to their last movement. If a literal branch reaches an undefined service-rate estimate or has no eligible vehicle, record its stopping state and reason. Each relocation is optimized within the state reached by the dispatch rule.

<!-- benchmark:scenario-summary:end -->

## Inputs and results

[Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.en.md)

The shared [submission template](solution_template.json) uses the following decision fields. `instance_id`, `status`, `objective`, `sources`, `trajectories`

[Solver source](solver_code/source/05_solver.py) · [Generator source](solver_code/source/04_instance_generator.py) · [Mathematical checker](solver_code/source/publication_check.py) · [Source manifest](solver_code/source_manifest.json)

All four source sign and transport-flow-domain branches, including literal halts, independently checked event by event and with exact per-relocation optimality or infeasibility.

For a template submission, put the solver’s native result object inside `decisions`, including any case-specific policy or certificate fields. The instance hash identifies the exact input file.

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

<!-- benchmark:paper-citation:start -->
## Paper reference

Ma, Rasulkhani, Chow, Klein (2019). A Dynamic Ridesharing Dispatch and Idle Vehicle Repositioning Strategy with Integrated Transit Transfers. *Transportation Research Part E*. [DOI](https://doi.org/10.1016/j.tre.2019.07.002) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->
