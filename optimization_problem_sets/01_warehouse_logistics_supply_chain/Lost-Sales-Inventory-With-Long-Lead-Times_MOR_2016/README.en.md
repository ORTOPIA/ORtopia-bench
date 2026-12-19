# Asymptotic Optimality of Constant-Order Policies for Lost Sales Inventory Models with Large Lead Times

**English** · [简体中文](README.md#chinese)

**P0490** · Warehousing, Logistics and Supply Chains

Finite-horizon lost-sales inventory policy optimization

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

Each period starts with the next shipment arriving. The retailer orders before demand is known and incurs costs for leftover stock and lost sales.
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

[LaTeX source](mathematical_model.tex)

![Mathematical model 1/2](assets/mathematical_model/page-01.svg)

![Mathematical model 2/2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario and model scope

## The planner’s decision

A retailer reviews one item at the start of each period. An order takes a fixed number of periods to arrive. If a customer wants more than the retailer can supply, the retailer loses the unfilled part of the sale. Stock left on the shelf carries into the next period and incurs a holding charge. The planner needs an ordering rule that minimizes the expected total of these two costs over the periods charged by the contract described below.

The inputs are the positive holding charge per unit per period, the positive penalty per unit of lost demand, the number of ordering periods, the delivery lead time, and the demand distribution. The ordering horizon and lead time are positive whole numbers of periods, with the horizon longer than the lead time. Demand is nonnegative, varies at random, and has a finite third moment. Each period’s demand is an independent draw from the same distribution.

## What happens in a period

At the start of the period the planner knows the stock carried over and the quantities due in each of the next delivery slots, including the slot due now. There is one slot per period of lead time. The retailer first receives the front shipment. Before seeing demand, the planner places an order, removes the received shipment from the schedule, advances the other shipments one slot, and puts the new order at the back. An order placed today arrives exactly one lead time later. The planner can use the horizon, current period, opening stock, opening delivery schedule, lead time, unit costs, and demand law. The rule may randomize. It has no access to the current demand realization or to future realizations.

Demand then arrives independently of the stock available after receipt. Sales use that stock up to the quantity requested. The retailer carries forward any surplus and loses any shortfall. At period end it charges holding cost on the surplus and the lost-sales penalty on the shortfall. At most one of the two amounts is positive. Under a given rule, the stock, outstanding deliveries, losses, and costs are jointly defined on the same probability space.

Ordering starts in period one and ends in the last ordering period. Operations continue for one full lead time after that period, with a zero order in each of those final periods. The last permitted order arrives in the last operating period. Costs are recorded in every period. The objective excludes the first lead time’s worth of costs, which the paper says are determined by the initial pipeline and demand. It includes every period from the following period through the final delivery period, inclusive. The expectation covers demand and any random ordering decisions. The objective is the infimum over all rules with this information and timing. These conventions come from Section 2, physical pages 4–5.

## Where the source leaves a decision for implementation

The paper prints zero on-hand stock and an all-zero delivery schedule at **index zero**. Its operating equations and decisions start at **period one**. The general transition between these indices is unspecified. The paper describes orders and shipments as quantities of goods and leaves their algebraic domain and any integrality requirement implicit. Its later comparison of constant-order rules and its bound on the size of orders under one optimal rule leave the full policy choice in place.

## What the ten generated cases establish

In these synthetic cases delivery takes one period. Demand is equally likely to be zero or one specified positive quantity. An empty first operating state follows here from the paper’s additional statements. For its zero-rate rule the stationary inventory is zero, so inventory at period three is zero almost surely. Any positive stock available after receipt would survive a zero-demand period with positive probability. Applying this observation at periods two and one shows that the zero-rate rule opens empty. Its first-period cost is consequently the lost-sales penalty on all of first-period demand. The paper makes this cost policy-independent. On a zero-demand first period every rule must therefore incur zero holding cost. Independence and the positive holding charge imply that both the opening stock and first delivery vanish almost surely. This argument retains the printed index-zero conditions. Its premises occur on physical pages 5, 6, and 8.

Choose the order using only the current inventory, outstanding shipment and time. A certificate of optimality must cover the full nonnegative continuous order domain. Report the policy and the expected sum of holding and lost-sales costs from the stated first operating state, including the post-ordering lead-time period.

<!-- benchmark:scenario-summary:end -->

## Inputs and results

[Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.en.md)

The shared [submission template](solution_template.json) uses the following decision fields. `instance_id`, `status`, `objective`, `objective_exact`, `exact_encoding`, `inputs`, `indices`, `demand_process`, `printed_initial`, `operating_root`, `optimality_certificate`, `state_policy_and_bellman_table`, `off_table_order`, `dimensions`, `backward_iteration_trace`, `forward_replay_trace`, `policy_tree`, `scope`

[Solver source](solver_code/source/05_solver.py) · [Generator source](solver_code/source/04_instance_generator.py) · [Mathematical checker](solver_code/source/publication_check.py) · [Source manifest](solver_code/source_manifest.json)

The finite-horizon policy is checked against the paper’s lost-sales and lead-time recursions and an attaining cost bound on the generated family.

Runtime requirements include Python 3.10+ (standard library)

For a template submission, put the solver’s native result object inside `decisions`, including any case-specific policy or certificate fields. The instance hash identifies the exact input file.

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```


One item is replenished across 1,001, 1,002 or 1,003 periods with a one-period lead time. Orders depend on actual opening stock and outstanding deliveries. Bellman recursion over the reachable states gives the policy and verifies its initial expected holding and lost-sales cost. The direct decision counts for I001, I002 and I003 are at least 1,001,001, 1,003,003 and 1,005,007, respectively.

<!-- benchmark:paper-citation:start -->
## Paper reference

David A. Goldberg, Dmitriy A. Katz-Rogozhnikov, Yingdong Lu, Mayank Sharma, Mark S. Squillante (2016). Asymptotic Optimality of Constant-Order Policies for Lost Sales Inventory Models with Large Lead Times. *Mathematics of Operations Research*. [DOI](https://doi.org/10.1287/moor.2015.0760) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->
