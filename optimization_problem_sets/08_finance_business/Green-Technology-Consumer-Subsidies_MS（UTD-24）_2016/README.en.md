# The Impact of Demand Uncertainty on Consumer Subsidies for Green Technology Adoption

**English** · [简体中文](README.md#chinese)

**P0473** · Finance and Business

Minimum expected consumer rebate expenditure with a price-setting supplier

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

The government sets a per-unit subsidy for consumers before the supplier chooses its posted price and production quantity. The aim is to meet the expected sales target at minimum expected public expenditure.
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

[LaTeX source](mathematical_model.tex)

![Mathematical model 1/2](assets/mathematical_model/page-01.svg)

![Mathematical model 2/2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario and model scope

A government wants a new electric vehicle to reach a stated sales target over one selling period. It can offer the same nonnegative rebate to every buyer who purchases the vehicle. To budget for the program, it needs to anticipate how the sole manufacturer will change both its list price and its production plan when the rebate is announced.

Both parties know the target, the unit production cost and the demand law. Customers respond to the list price less the rebate. At that effective price, market demand equals a nominal forecast plus a random demand shock with mean zero. The forecast is positive, twice differentiable and decreasing on the relevant range. Even at a list price equal to unit cost, nominal demand without a rebate falls short of the target.

After observing the rebate, the manufacturer commits to a price and a production quantity before demand is known. Customers buy the smaller of available production and realized demand. The manufacturer receives the list price per unit sold and pays the marginal cost on every unit produced. Unsold units have zero salvage value, and the penalty for unmet demand is zero. The manufacturer chooses the price and quantity that give it the greatest expected profit.

The government pays the rebate on each actual purchase. A policy qualifies if expected sales under the manufacturer’s response reach or exceed the target. Find the qualifying policy with the smallest expected total payment, together with the resulting list price, production and expected sales.

One frozen case makes this decision concrete. Production costs 3 per unit and the target is 3 units in expectation. Nominal demand is 8 minus twice the effective price, and the shock is continuous and uniform between −1 and 1. Production and realized demand are nonnegative, and the case allows continuous quantities. Report a subsidy and its producer response. Compare all admissible price and production choices, including the boundaries, when establishing the minimum expected public payment.

<!-- benchmark:scenario-summary:end -->

## Inputs and results

[Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.en.md)

The shared [submission template](solution_template.json) uses the following decision fields. `instance_id`, `status`, `actions`, `expected_sales`, `supplier_profit`, `objective`, `supplier_certificate`, `lower_bound`, `upper_bound`, `government_certificate`, `slack_feasible_response`

[Solver source](solver_code/source/05_solver.py) · [Generator source](solver_code/source/04_instance_generator.py) · [Mathematical checker](solver_code/source/publication_check.py) · [Source manifest](solver_code/source_manifest.json)

For the affine-demand, continuous uniform-shock family, check the producer response over all admissible prices and nonnegative production, both sides of cost and the support boundaries. Check all nonnegative subsidies and exact matching bounds on expected government expenditure. The ten parameter strata share the same mathematical dimension.

For a template submission, put the solver’s native result object inside `decisions`, including any case-specific policy or certificate fields. The instance hash identifies the exact input file.

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

<!-- benchmark:paper-citation:start -->
## Paper reference

Maxime C. Cohen, Ruben Lobel, Georgia Perakis (2016). The Impact of Demand Uncertainty on Consumer Subsidies for Green Technology Adoption. *Management Science*. [DOI](https://doi.org/10.1287/mnsc.2015.2173) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->

## Million-variable large instances

These cases use a coupled extension of the original model. Every consumer group faces the same subsidy, supplier price and order quantity. Each group has a conditional demand distribution and an expected sales quantity. Their combined sales determine whether the adoption target is met. Averaging the paired densities exactly recovers the original uniform distribution for every common policy. The first case contains three policy variables and 1,000,000 group sales variables.

```bash
python generator.py --scale large --out generated
python generator.py --solve --instance generated/large/I001/instance.json --time-limit 3600 --output generated/large/I001/solution.json
python generator.py --check --instance generated/large/I001/instance.json --solution generated/large/I001/solution.json
```
