# A Unified Framework for Rich Routing Problems with Stochastic Demands

**English** · [简体中文](README.md#chinese)

**P0497** · Warehousing, Logistics and Supply Chains

Stochastic waste collection inventory-routing problem

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

Before waste volumes are known, the planner selects service dates, post-collection free space and vehicle routes, balancing regular routing, overflow and emergency-trip costs.
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

[LaTeX source](mathematical_model.tex)

![Mathematical model 1/7](assets/mathematical_model/page-01.svg)

![Mathematical model 2/7](assets/mathematical_model/page-02.svg)

![Mathematical model 3/7](assets/mathematical_model/page-03.svg)

![Mathematical model 4/7](assets/mathematical_model/page-04.svg)

![Mathematical model 5/7](assets/mathematical_model/page-05.svg)

![Mathematical model 6/7](assets/mathematical_model/page-06.svg)

![Mathematical model 7/7](assets/mathematical_model/page-07.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario and model scope

A collection operator must decide when to visit its containers, how much waste to plan to remove, which truck will visit each site and when service can start. A collection delivers empty space. Waste deposited afterward uses that space. A large collection today can prevent tomorrow's overflow, but it also uses more of today's truck capacity. The operator chooses the regular plan for the whole horizon before observing the deposits.

Each container has measured initial empty space, a capacity, permitted visit calendars, a finite list of empty-space targets and a generation forecast with an error distribution. Choose one calendar per container and one target at each regular visit. At most one truck can serve a container in a period. Its planned pickup is the target less expected space before collection. Update expected space after service by subtracting that period's forecast. It must remain nonnegative through the morning after the last planned service day. If actual space exceeds the regular target, the model discards the excess space in its inventory accounting. If there is an overflow and no regular collection that day, an emergency collection restores space to capacity.

The trucks have known capacities, permitted start and end depots, access restrictions, directed distances and travel times, service durations, start windows and maximum tour durations. A truck may end at a different depot. Successive destination and origin choices must have a depot in common. An unavailable truck must have a permitted pair of endpoints at zero directed distance. Respect flow at containers and disposal sites, carry the depot arrival into the next applicable departure and allow early arrivals to wait. Repeated visits to a facility can use separate node copies. Expected cumulative pickups must fit the truck at every container. Unloading clears the recorded load and the truck must reach its destination with zero recorded load. Daily and whole-horizon workload bounds are retained. Facilities can receive the waste without an inventory limit.

Minimize the sum of three costs. Pay for truck deployment, distance driven and elapsed tour time. Charge each overflow according to its probability, adding the emergency fee only when regular service is absent. Include the initial state and the first state after the horizon. For each disposal-delimited trip, charge the probability that its realized total strictly exceeds truck capacity, multiplied by the average priced round trip from its containers to their nearest disposal facility and by the specified risk multiplier. For this last calculation the paper uses identical independent forecast errors. Its stock-out calculation can use the joint forecast law. The model prices recourse within the advance plan and omits some later cost reductions that an actual emergency collection can bring.

In the ten supplied cases a single truck operates on two days, travelling from A to B and then from B to A. Every container must be served both days. At each visit choose its low or high target. Every day admits one trip containing all containers followed by one disposal copy. This follows from positive pickups, the empty destination and the time needed to unload twice. Test every feasible order and copy against access, travel, service windows and shift length, and test both daily expected loads. Independent deposits differ from forecast by two units in either direction with equal probabilities. A low first-day target gives the container a one-half probability of overflow the next morning. A high target prevents that overflow. Either final target covers the largest possible last-day deposit. The first trip's load is known, while the second trip's load includes one preceding-day error per container.

The end of day two has an arrival at A and no subsequent tour in the horizon. The file accepts that arrival with an equal cost-free boundary count, a zero admissible terminal load and zero regular visits after the horizon. The article's repair operator connects to the next actual available tour. Its printed last-period continuity equation needs this boundary annotation to be executable. The task is to return routes, times and target levels attaining the minimum modeled total cost, with expected inventories and loads that support the plan.

Submit the daily routes and inventory targets for both days. Report the expected objective split into planned routing, overflow and emergency-trip charges. Use all named disposal copies when checking competing tours and the given demand law when checking the risk terms.

<!-- benchmark:scenario-summary:end -->

## Inputs and results

[Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.en.md)

The shared [submission template](solution_template.json) uses the following decision fields. `instance_id`, `status`, `objective_value`, `objective_exact`, `lower_bound`, `upper_bound`, `lower_bound_exact`, `upper_bound_exact`, `components_exact`, `actions`, `certificate`

[Solver source](solver_code/source/05_solver.py) · [Generator source](solver_code/source/04_instance_generator.py) · [Mathematical checker](solver_code/source/publication_check.py) · [Source manifest](solver_code/source_manifest.json)

For two-day, single-truck stochastic waste collection, check both depot changes, period-specific route timing, capacity, inventory targets, and the expected routing, overflow and emergency-trip costs. Exhaustively evaluate all feasible named tours and discrete inventory choices over these generated inputs; confirm matching global objective bounds.

For a template submission, put the solver’s native result object inside `decisions`, including any case-specific policy or certificate fields. The instance hash identifies the exact input file.

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```


The three large cases have 706, 708 and 710 collection points, one dump and two depot endpoints in one municipal network. One vehicle serves two consecutive days. First-day inventory and random shocks affect second-day load and overcapacity risk. Each ordered pair of distinct nodes has a routing variable and a time-propagation inequality in each period. The model therefore has at least 1,003,944, 1,009,620 and 1,015,312 variables and as many constraints, respectively. The original routing and inventory dynamic programs exploit the road groups. The independent checker replays every time inequality and recomputes the stochastic objective.

<!-- benchmark:paper-citation:start -->
## Paper reference

Iliya Markov, Michel Bierlaire, Jean-François Cordeau, Yousef Maknoon, Sacha Varone (2018). A Unified Framework for Rich Routing Problems with Stochastic Demands. *Transportation Research Part B*. [DOI](https://doi.org/10.1016/j.trb.2018.05.015) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->
