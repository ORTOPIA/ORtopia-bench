# Learning to Order for Inventory Systems with Lost Sales and Uncertain Supplies

**English** · [简体中文](README.md#chinese)

**P0488** · Warehousing, Logistics and Supply Chains

Finite-horizon inventory ordering with delayed random supply and lost sales

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

Orders have a fixed lead time and uncertain delivered quantities. New orders are placed after receipts and before demand is known. Leftovers carry forward, while unmet demand is lost, creating a trade-off between holding and lost-sales costs.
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

Replenishing a retailer when deliveries and sales are censored

A retailer sells one product and reviews stock at the start of each period. It opens the planning horizon with empty shelves and no outstanding orders. The manager checks the stock and the quantities due to arrive, then receives the shipment ordered a fixed positive number of periods earlier. Seeing how much actually arrived, the manager orders for delivery after the same lead time. Customers arrive after that decision. They buy up to the stock available. Customers who cannot be served leave, and the store records sales without a count of how much additional demand it missed.

The manager needs a rule for ordering throughout the horizon that minimizes the expected total cost. The store pays a known holding charge on every unit left at the end of each period and a known penalty on every unit of demand lost. An order can use the history of stock, outstanding orders and deliveries through the current shipment. The manager knows how the supplier fulfills an order, while the demand and supply-input distributions are unknown. An order that arrives in full may reveal only that the supplier had enough capacity. The store also knows an upper bound on the best long-run constant order at which mean delivery is strictly below mean demand. This bound sets the range of quantities studied by the learning rule.

In the ten recorded cases, deliveries take one period and are limited to the smaller of the order and the supplier's capacity. Holding costs 1.5 per unit and lost demand costs 1 per unit. The upper bound for the best constant order is one unit. For evaluation, demand is 1 or 1.25 with probabilities three quarters and one quarter. Capacity is 0.25, 1 or 1.25 with probabilities one half, one quarter and one quarter. Demand and capacity are independent, with a fresh pair each period. The three planning horizons are 16,384, 65,536 and 1,048,576 periods. These distributions are available to the evaluator only.

The prescribed learning rule starts with evenly spaced candidate orders from zero to one. It orders the largest surviving quantity throughout each epoch. When that order reaches the store, its delivery tells the manager what each smaller candidate would have received. The manager tracks the stock those candidates would have carried and uses deliveries and beginning stock after burn-in to score them. It retains candidates within the specified inclusive allowance of the lowest score. Compute the specified learning policy’s orders and finite-horizon expected cost. Prove the best cost over admissible policies, evaluate the best constant order’s long-run cost, and use that benchmark to report regret. The separately named distribution-dependent threshold in Theorem 1 has no published numerical value for these inputs.

<!-- benchmark:scenario-summary:end -->

## Inputs and results

[Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.en.md)

The shared [submission template](solution_template.json) uses the following decision fields. `paper`, `instance_id`, `status`, `actions`, `objective`, `objective_kind`, `lower_bound`, `upper_bound`, `absolute_gap`, `exact_bounds`, `optimal_constant_order`, `long_run_constant_cost_exact`, `regret`, `regret_exact`, `certificate`, `witness`, `second_witness`

[Solver source](solver_code/source/05_solver.py) · [Generator source](solver_code/source/04_instance_generator.py) · [Mathematical checker](solver_code/source/publication_check.py) · [Source manifest](solver_code/source_manifest.json)

Evaluate printed Algorithm 1 with the supplied fixed constant and six-atom random-capacity law. Check exact finite-horizon optimum over admissible nonanticipating policies, long-run constant-order benchmark, regret and two seeded history replays. An unrestricted numerical threshold for Theorem 1 is unspecified in the paper.

For a template submission, put the solver’s native result object inside `decisions`, including any case-specific policy or certificate fields. The instance hash identifies the exact input file.

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

<!-- benchmark:paper-citation:start -->
## Paper reference

Boxiao Chen, Jiashuo Jiang, Jiawei Zhang, Zhengyuan Zhou (2024). Learning to Order for Inventory Systems with Lost Sales and Uncertain Supplies. *Management Science*. [DOI](https://doi.org/10.1287/mnsc.2022.02476) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->
