# A Methodology Based on Evolutionary Algorithms to Solve a Dynamic Pickup and Delivery Problem Under a Hybrid Predictive Control Approach

**English** · [简体中文](README.md#chinese)

**P0484** · Warehousing, Logistics and Supply Chains

Predictive pickup and delivery routing with uncertain requests

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

At each call, routes start from actual vehicle positions and insert the new pickup before its drop-off. Predicted calls with the same observed history share a decision, and the next actual call triggers replanning.
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

[LaTeX source](mathematical_model.tex)

![Mathematical model 1/2](assets/mathematical_model/page-01.svg)

![Mathematical model 2/2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario and model scope

A call reaches a dial-a-ride dispatcher while the vehicles are following their last instructions. The dispatcher needs to know where each vehicle is, who is aboard, and which promised stops it still owes. She assigns the caller to one vehicle and inserts a pickup and a delivery into its remaining itinerary. Earlier passengers keep their vehicles and the relative order of their outstanding stops. The dispatcher considers how today’s insertion will affect both those passengers and the ability to serve the next caller. Only the current route set goes to the drivers. A forecast call becomes actionable when it is received.

Each time she issues routes, the dispatcher records a price for the pending work of the whole fleet. This receipt measures predicted passenger-minutes. Each leg contributes its duration times the number aboard before the leg. Each pickup also contributes the time from issuing this route through completion of service at that pickup. The dispatcher compares successive receipts on each possible call history and minimizes their probability-weighted signed changes. The 2015 paper studies demand estimated by origin and destination zone. Its two-hour experiment used nine four-seat vehicles in about 81 km². The ten frozen cases use synthetic call histories, one seat per vehicle, one unit per passenger, travel on a line at 20 km/h and zero transfer delay. Fleet size, capacity, service area and demand law are inputs to the general problem. (Muñoz-Carpintero et al., 2015, §§2.1–2.2, 4.1, 4.4.)

In small_01, call event 25 occurs at minute 91. Three empty vehicles are at kilometres 4, 13 and 21. They have promised P1 a ride from 5 to 9, P2 from 14 to 22 and P3 from 22 to 26. P4 now requests a ride from 35 to 32. The three incoming routes cost 15, 27 and 15 passenger-minutes.

The next call occurs at minute 99. With probability three quarters, P5 requests a ride from 12 to 45. With probability one quarter, P6 requests a ride from 26 to 20. In each branch, move the fleet along its current instructions to the new call time before inserting that request. Compare the fleet prices of successive issued plans and weight the increments by branch probability. The paper’s operating experiment separately measures service over time.

<!-- benchmark:scenario-summary:end -->

## Inputs and results

[Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.en.md)

The shared [submission template](solution_template.json) uses the following decision fields. `instance_id`, `status`, `family`, `scope`, `pricing`, `encoding`, `dimensions`, `applied_action`, `baseline_routes`, `policy`, `physical_transitions`, `stage_trace`, `objective_certificate`, `printed_operator_diagnostic`, `Bellman_postorder_trace`

[Solver source](solver_code/source/05_solver.py) · [Generator source](solver_code/source/04_instance_generator.py) · [Mathematical checker](solver_code/source/publication_check.py) · [Source manifest](solver_code/source_manifest.json)

The released form uses elapsed route time measured from each issued plan, cumulative travel times, post-stop loads and the cited pickup indicator. An independent rational Bellman recursion enumerates all capacity-feasible pickup/delivery insertions over the scenario tree, replays the submitted policy and original price increments and proves equality of its cost with the root lower bound.

Runtime requirements include Python standard library

For a template submission, put the solver’s native result object inside `decisions`, including any case-specific policy or certificate fields. The instance hash identifies the exact input file.

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

Two taxis respond to 20 successive potential calls. Demand history changes vehicle positions and future assignments. The original dynamic program exports the assigned taxi for every positive-probability history. The checker replays the assignments, pickup and delivery order, and costs. Each case has at least 1,048,575 direct decision variables.

<!-- benchmark:paper-citation:start -->
## Paper reference

Diego Muñoz-Carpintero, Doris Sáez, Cristián E. Cortés, Alfredo Núñez (2015). A Methodology Based on Evolutionary Algorithms to Solve a Dynamic Pickup and Delivery Problem Under a Hybrid Predictive Control Approach. *Transportation Science*. [DOI](https://doi.org/10.1287/trsc.2014.0569) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->
