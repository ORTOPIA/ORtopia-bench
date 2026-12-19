# Dynamic Pricing and Lead-Time Quotation for a Multiclass Make-to-Order Queue

**English** · [简体中文](README.md#chinese)

**P0485** · Finance and Business

Stationary demand control for a reflected workload

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

Customers choose an order class from a menu of prices and promised lead times. Classes share a production station. The firm adjusts pricing and processing to workload and can pay to expedite an order to meet its deadline.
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

A customer arriving at the plant sees a menu of goods, prices and promised completion times. Each good and promised time together define a product. The plant sets the available promises in advance. A longer wait for the same good carries a lower price. Customers decide on arrival whether to buy and which option to take. By changing the prices, the plant influences both the number of orders and the mix of promises it must honor. Its operating objective is to maximize long-run expected sales revenue less expediting expense per unit time. Each class has a hard promise of zero probability of late completion.

One production resource serves all classes. The plant starts empty, with unlimited waiting space for each class. It can interrupt an order and later resume it, and it serves orders within a class in arrival order. It can allocate time only to a class with work. Total processing time allocated during any interval cannot exceed the length of that interval. Paying a class-specific expediting fee completes an outstanding order immediately. Independent Poisson clocks generate arrivals at the rates induced by the current menu. Within each class, processing times are independent draws from the same distribution, with positive mean and finite squared coefficient of variation. The service and arrival primitives are mutually independent. Prices, service allocations and expediting decisions use only information available at the time.

## What an extra order costs

Two revenue calculations establish the pricing benchmarks. The first finds the most profitable sales mix in revenue terms over all attainable order rates, before imposing capacity. Its total order rate measures market size. The second maximizes revenue among the mixes that use exactly all processing capacity, counting each order at its mean processing time. Both benchmarks serve every class. The difference between the two mixes determines the offset in the pricing loss. The curvature of revenue at the first mix determines the cost of adjusting demand. The full-use rate and promised time of each class determine its scaled backlog allowance.

## Running the plant near full utilization

For large markets and proportionally fast production, the paper approximates the queues by a reflected diffusion. Workload is the sum of scaled class backlogs weighted by their scaled mean processing times. Applying these same weights to the backlog allowances gives the workload ceiling. The manager chooses one measurable rule for every workload from empty to full. At each instant it reads the current workload and returns an action anywhere in a prescribed symmetric interval of real numbers. The drift of workload equals the negative of that action. Arrival and service variability produce Brownian fluctuations.

Workload and both cumulative boundary adjustments start at zero. Idleness adds a lower push only at zero. Expediting removes workload only at the ceiling. Both totals are continuous and nondecreasing. Reflection determines the pushes needed under the chosen rule. The manager minimizes the long-run upper limit of expected cumulative cost divided by elapsed time. The running charge is the pricing-loss coefficient times the square of the current action plus its offset, with the addition performed before squaring. The plant also pays for each unit of expedited workload. Idleness has zero direct charge.

For a given aggregate action, the plant distributes the demand adjustment across classes to minimize lost revenue and recovers prices by inverse demand. Least-slack scheduling keeps the same fraction of each class’s backlog allowance in use in the diffusion. Expediting at the ceiling uses the class with the lowest cost per unit of workload removed. The paper gives separate bounds for class and aggregate adjustments. The class reconstruction respects both the class bounds and attainable demand on the ten generated inputs.

## Interpreting the plant’s operating cost

Determine the unconstrained nominal revenues and the nominal revenues at full utilization from the supplied primitives. For the workload diffusion, report a feedback rule on the full interval, its long-run expected cost or certified enclosure, and how the corresponding aggregate action affects class prices and expediting. A rate of upper-boundary reflection must be converted into orders using the specified service and market scales. Distinguish the model’s expected rates from realized order histories at a finite plant.

The operating model is from Çelik and Maglaras, *Dynamic Pricing and Lead-Time Quotation for a Multiclass Make-to-Order Queue* (2008), physical PDF pages 3–10.

<!-- benchmark:scenario-summary:end -->

## Inputs and results

[Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.en.md)

The shared [submission template](solution_template.json) uses the following decision fields. `instance_id`, `model_sha256`, `dimensions`, `derived`, `economic_certificate`, `stochastic_certificate`, `class_reconstruction`, `formula_sources`, `status`, `objective`, `shooting`, `reference_branch`, `feedback`, `verification`, `invariant_check`

[Solver source](solver_code/source/05_solver.py) · [Generator source](solver_code/source/04_instance_generator.py) · [Mathematical checker](solver_code/source/publication_check.py) · [Source manifest](solver_code/source_manifest.json)

The reflected workload starts empty. The feedback must attain the HJB bound, including costs on both boundaries. The optimal average cost is enclosed numerically when no rational expression is available.

Runtime requirements include Python 3.10+ (standard library)

For a template submission, put the solver’s native result object inside `decisions`, including any case-specific policy or certificate fields. The instance hash identifies the exact input file.

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

<!-- benchmark:paper-citation:start -->
## Paper reference

Sabri Çelik, Costis Maglaras (2008). Dynamic Pricing and Lead-Time Quotation for a Multiclass Make-to-Order Queue. *Management Science*. [DOI](https://doi.org/10.1287/mnsc.1070.0836) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->

## Large instances · original nominal SKU demand

The original workload drift remains one stationary feedback. Equation (4) also optimizes one nominal demand for each product, subject to a single facility capacity. Each large instance contains over one million distinct goods. Four catalogue groups specify common lead-time/service primitives and positive, heterogeneous market potentials for their individual goods. If weight rⱼ sums to one within a group, the SKU demand intercept and its lead-demand numerator equal rⱼ times the group totals. Each SKU has its own selling price and rate. The Gurobi model links a separate posted price and demand rate for each product through its demand curve. Prices determine revenue and the rates share the facility capacity. The first case has 1,000,494 adjustable prices, 2,000,988 model variables and 1,000,495 constraints. Submit posted_prices_by_good and nominal_demand_by_good inside sku_market. Each catalogue group accepts a common rational quote or itemized numerators over a common denominator. All rates face the same capacity multiplier. For any group demand, Cauchy–Schwarz shows that the maximum group revenue occurs at a proportional SKU split. The per-good rates, workload capacities, drift contributions and independent diffusion variances then sum to their four group values. The original scalar HJB shooting solver certifies the reflected workload control using those sufficient statistics. The checker validates every nominal rate and the shared capacity by exact rational arithmetic, as well as the original HJB interval certificate.
