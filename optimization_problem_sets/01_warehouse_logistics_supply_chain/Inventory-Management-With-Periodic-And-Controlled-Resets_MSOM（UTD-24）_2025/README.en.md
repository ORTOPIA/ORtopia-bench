# Optimal Policy for Inventory Management with Periodic and Controlled Resets

**English** · [简体中文](README.md#chinese)

**P0489** · Warehousing, Logistics and Supply Chains

Discounted water inventory control with a flushing deadline

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

Each morning, the household keeps or drains its existing water, then purchases within the remaining capacity before demand is observed. The age limit forces a drain, and topping up alone does not reset the time since the last drain.
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

[LaTeX source](mathematical_model.tex)

![Mathematical model 1/2](assets/mathematical_model/page-01.svg)

![Mathematical model 2/2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario and model scope

A household without continuous water service buys potable water in bulk from a communal source at the beginning of the day. Its storage tank needs to be emptied periodically for cleaning. The person managing the tank must decide when to discard water already paid for and how much to buy for the day ahead. Keeping water can save a purchase, but the health cost of drinking it rises with the time since the last flush. Buying too little can leave household demand unmet. This is the residential water problem in Section 2.1 of Lee et al., *Optimal Policy for Inventory Management with Periodic and Controlled Resets*, physical PDF pages 9–11.

## The morning decision

The manager knows how much water is in the tank, the number of days since it was last emptied, and the outcomes of previous days. First the manager either keeps all the water or flushes the entire tank. A flush incurs a charge per unit discarded and immediately sets both the amount in storage and the elapsed time to zero. The manager then chooses any nonnegative real purchase quantity up to the remaining capacity. Both decisions are made before learning today's demand. A flush leaves the full capacity available for a purchase that same morning.

Demand is a nonnegative quantity drawn independently each day from the same distribution. The household consumes the smaller of demand and the amount available after purchase. Unmet demand incurs a penalty per unit and is lost. Unused water becomes the next morning's inventory. Consumed water incurs a health cost per unit at the age in effect after the flushing decision. Topping up the tank leaves that age in effect. Tomorrow's age is one day greater, so the morning after a flush has age one, whatever the demand was. Flushing is optional before the maximum permitted age and compulsory upon reaching it, even if the tank is empty.

## What the manager minimizes

Starting from a given morning inventory and age, choose a rule for successive mornings that minimizes the expected discounted sum of purchase costs, shortage penalties, health costs on water consumed, and charges for water flushed. The first day receives full weight. Each following day's weight is the preceding day's weight times a fixed factor from zero up to, but excluding, one. The horizon extends indefinitely. All three unit charges for purchase, shortage and flushing are nonnegative. The health rate is a nonnegative, nondecreasing function of elapsed time. Inventory, demand and purchases are water quantities that can take fractional values. Age is a nonnegative whole number of days.

Section 2.1 leaves the initial conditions, numerical capacity, reset interval, rates, health-cost schedule and demand distribution to the application. Initial inventory is the water found before the first decision. If it exceeds capacity, the household can flush it and buy within capacity. Starting with stored water can therefore have a different cost from starting fresh, even when the best purchase after every future flush is known.

## Ten synthetic operating cases

The supplied computation assigns each of ten households a precisely specified starting state and a synthetic demand distribution with finitely many rational amounts and probabilities. Each distribution governs every day of its own case. The calculation compares keeping and buying with flushing and buying fresh, including at all demand outcomes that can follow the chosen action. Exact rational dynamic programming gives both the expected cost from the specified morning and the cost from a fresh tank over the full discounted horizon.

In small_01, the tank holds 21 units and must be flushed at age five. Daily demand is 0, 8, 16 or 28 units with probabilities 2/15, 4/15, 2/5 and 1/5. Compare the eligible actions starting with 3.5 units at age four and those starting with a fresh, empty tank. The paper separately illustrates the model with a truncated-normal demand law and a weekly deadline on physical page 25.

<!-- benchmark:scenario-summary:end -->

## Inputs and results

[Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.en.md)

The shared [submission template](solution_template.json) uses the following decision fields. `instance_id`, `status`, `objective`, `fresh_value`, `initial_bounds`, `fresh_bounds`, `daily_flush_zero_purchase_initial_bound`, `initial_decision`, `fresh_decision`, `dimensions`, `cycle_iteration_trace`, `certificate`, `policy_interpretation`, `scope`

[Solver source](solver_code/source/05_solver.py) · [Generator source](solver_code/source/04_instance_generator.py) · [Mathematical checker](solver_code/source/publication_check.py) · [Source manifest](solver_code/source_manifest.json)

The infinite-horizon discounted cost is checked at the supplied starting state and at a fresh reset. The inputs use finite rational demand laws.

The solver requires Python 3.10+. Install NumPy for the exact large-instance dynamic program and its checker.

For a template submission, put the solver’s native result object inside `decisions`, including any case-specific policy or certificate fields. The instance hash identifies the exact input file.

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

<!-- benchmark:paper-citation:start -->
## Paper reference

Yoon Lee, Yonatan Mintz, Anil Aswani, Zuo-Jun Max Shen, Cong Yang (2025). Optimal Policy for Inventory Management with Periodic and Controlled Resets. *Manufacturing & Service Operations Management*. [DOI](https://doi.org/10.1287/msom.2022.0318) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->
