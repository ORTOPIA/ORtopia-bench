# Hybrid Adaptive Predictive Control for a Dynamic Pickup and Delivery Problem

**English** · [简体中文](README.md#chinese)

**P0483** · Warehousing, Logistics and Supply Chains

Two-step predictive assignment for pickup and delivery

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

The dispatcher assigns a vehicle to the known request and inserts its pickup before its drop-off in the existing stop order. Routes for the next call depend on which historical origin–destination type occurs.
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

When a passenger calls, the dispatcher knows where that passenger wants to board and alight. The dispatcher also knows where each vehicle is, who is aboard, and which stops it has promised to visit in order. Inserting the new trip can keep someone already aboard in the vehicle longer and make someone still at a pickup wait longer. To assess a candidate insertion, the dispatcher follows the whole fleet to the forecast time of the next call. Each plausible origin–destination pair then receives its own best follow-up insertion. Historical frequencies give those alternatives their weights. Only the dispatch for the caller on the line takes effect now. Cortés and colleagues studied this decision in a three-hour simulation inspired by travel patterns in Santiago, using nine four-seat vehicles. They calibrated a forecast interval of 4.8 minutes for nine zones and 2.4 minutes for four zones. Those values describe the published experiment. See original PDF p. 4 (journal p. 30), Eq. (3), pp. 7–8 (33–34), Eqs. (11)–(16), and pp. 11–13 (37–39), §4 and Figs. 3–5.

In small_01, two empty vehicles start at kilometre 0 and kilometre 0.5. Each already has one passenger to pick up and deliver. At minute zero, passenger 3 requests a ride from kilometre 1.5 to kilometre 2.5. For each possible insertion, advance both vehicles to the forecast call at minute 2.5, then choose a follow-up insertion for each of 25 possible requests. Their probabilities come from historical frequencies. Both vehicles travel at 0.5 km per minute, and service takes zero time.

<!-- benchmark:scenario-summary:end -->

## Inputs and results

[Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.en.md)

The shared [submission template](solution_template.json) uses the following decision fields. `instance_id`, `tier`, `status`, `objective`, `objective_value`, `clock_contract`, `alpha`, `probabilities`, `historical_counts`, `baseline_costs`, `subtracted_baseline_sum`, `initial_pre_insertion_states`, `apply_current_action`, `apply_current_routes`, `contingent_future_policy`, `certificate`, `dimensions`, `capacity`, `score_columns`, `trace_reader`, `enumeration_trace`, `formula_sources`, `scale_provenance`, `construction_crosswalk`, `scope`, `input_sha256`

[Solver source](solver_code/source/05_solver.py) · [Generator source](solver_code/source/04_instance_generator.py) · [Mathematical checker](solver_code/source/publication_check.py) · [Source manifest](solver_code/source_manifest.json)

For the two-stage route-origin form of Eqs. (11), (15) and (16), the checker reconstructs every legal common insertion, each forecast branch, current and contingent vehicle routes, prefix loads, and clocks from the input. A separate prefix dynamic program proves each branch bound and verifies the expected terminal fleet cost less the known baseline. Tied optimal dispatches can supply their own routes.

Runtime requirements include Python standard library

For a template submission, put the solver’s native result object inside `decisions`, including any case-specific policy or certificate fields. The instance hash identifies the exact input file.

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```


Two vehicles share a current pickup and delivery. After the next origin and destination are observed, either vehicle may handle the request. The cases have 1,000,000, 1,002,001 and 1,004,004 positive-probability future orders. The checker verifies insertions, clocks, loads and fleet cost over all OD pairs. The direct decision counts for I001, I002 and I003 are at least 1,000,001, 1,002,002 and 1,004,005, respectively.

<!-- benchmark:paper-citation:start -->
## Paper reference

Cristián E. Cortés, Doris Sáez, Alfredo Núñez, Diego Muñoz-Carpintero (2009). Hybrid Adaptive Predictive Control for a Dynamic Pickup and Delivery Problem. *Transportation Science*. [DOI](https://doi.org/10.1287/trsc.1080.0251) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->
