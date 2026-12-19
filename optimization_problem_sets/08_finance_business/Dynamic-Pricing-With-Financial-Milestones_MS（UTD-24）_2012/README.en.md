# Dynamic Pricing with Financial Milestones: Feedback-Form Policies

**English** · [简体中文](README.md#chinese)

**P0486** · Finance and Business

Product pricing with sales and revenue milestone penalties

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

The seller posts a price before observing the current customer’s purchase decision. At scheduled milestones, cumulative unit sales and cumulative revenue are checked separately, with penalties for each shortfall.
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

[LaTeX source](mathematical_model.tex)

![Mathematical model 1/3](assets/mathematical_model/page-01.svg)

![Mathematical model 2/3](assets/mathematical_model/page-02.svg)

![Mathematical model 3/3](assets/mathematical_model/page-03.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario and model scope

## The selling decision

A seller starts with a fixed inventory of a homogeneous good and chooses prices throughout a finite selling horizon. Such a problem arises in residential development, where presales help finance construction and a lender may review both the number of units sold and the receipts collected by particular dates. A higher price earns more on a completed sale. A lower price increases the chance that the next customer buys, but a unit sold today is unavailable for a later sale.

Potential customers arrive according to a homogeneous Poisson process with a known rate. Each customer's willingness to pay for one unit is an independent draw from a known distribution, independent of arrival times. The seller commits to the quote **before learning the customer's willingness to pay or purchase decision**. If a whole unit is available and the customer is willing to pay at least the quote, the customer buys one unit at that price. Otherwise there is no transaction.

The seller can use the clock, past demand observations and past prices to set subsequent quotes. All time processes, including the posted price, cumulative sales and cumulative revenue, are right continuous with left limits. If a sale triggers an immediate price change, the buyer pays the quote already offered. The updated price applies to subsequent buyers. Milestones determine when penalties are assessed. The seller can change prices between those dates.

## Inventory, receipts and milestones

The sales ledger counts units sold. The revenue ledger adds the actual quote paid on each sale. Both start at zero. The last available unit earns its pre-sale quote before sales stop. Both ledgers then keep their closing balances for any assessments still to come. Inventory is a hard limit throughout the selling horizon with probability one. The seller may finish with unsold stock.

Sales and revenue have separate dated target lists. Either list may be empty. Dates increase strictly and cumulative targets do not decrease within each original list. Targets are nonnegative. A sales target can be fractional and cannot exceed initial capacity. Combine the lists with the start and end of the selling period, merging dates only when they are equal. The starting targets are zero. At a shared date assess both targets. Enter zero for a target type absent on that date and retain the original lists to distinguish absence from an expressly scheduled zero. Either terminal target is optional.

At each positive date on the combined calendar, charge a fixed positive amount per unit of cumulative sales shortfall and a separately specified positive amount per unit of cumulative revenue shortfall. Meeting or exceeding a target gives zero shortfall for that target. A miss incurs its charge and the policy remains feasible. Later revenue reviews still use all gross transaction receipts, including receipts earned before an earlier penalty. The seller seeks the supremum, over feasible pricing policies, of expected terminal gross receipts less all milestone charges. Sales, receipts and the purchase rate result from pricing and customer behavior.

## Demand conditions in the paper

Willingness to pay lies between zero and a finite positive upper endpoint. Its survival probability is continuously differentiable on that interval and has the ordinary inverse used to recover a price from its purchase probability. Expected revenue per unit time is strictly concave as a function of the purchase rate. The price that maximizes this revenue rate and its corresponding purchase rate serve as references. The average pace needed to sell the stock by the end and the pace needed to meet each dated sales target must lie below the reference purchase rate by a common positive margin. Each revenue target divided by its date must leave the same margin below the reference revenue rate. The density has positive lower and upper bounds from the reference price through the upper endpoint. The revenue-rate slope has a positive lower bound at the reference purchase rate reduced by half the margin.

The inventory-depletion and target-tracking prices describe what average rates imply for prices. The printed stochastic formulation leaves the initial quote and pointwise quote range unspecified. It retains both shortfall terms at each common date. For example, a policy that has accumulated negative receipts can incur a shortfall against a zero revenue target. The paper separately studies a deterministic problem with hard targets and a feedback policy for initially unknown demand. The known-demand stochastic formulation appears in Section 2 of Besbes and Maglaras, *Dynamic Pricing with Financial Milestones: Feedback-Form Policies*, Management Science 58(9), 2012, pp. 1717–1719.

## Finite benchmark and reported bounds

The cases use an integer initial inventory and uniform willingness to pay. Reconstruct the combined milestone calendar from the two source calendars. Submit a price policy that can be executed from past sales, revenue and the current time, and a certified lower bound on its expected net receipts. Also give an upper bound applicable to every admissible nonanticipating policy. If the two endpoints differ, report their gap as the maximum possible improvement. When the terminal revenue target exceeds all realizable revenue, the terminal shortfall simplifies to a linear expression.

<!-- benchmark:scenario-summary:end -->

## Inputs and results

[Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.en.md)

The shared [submission template](solution_template.json) uses the following decision fields. `instance_id`, `status`, `objective`, `absolute_gap_upper`, `policy`, `certificate`

[Solver source](solver_code/source/05_solver.py) · [Generator source](solver_code/source/04_instance_generator.py) · [Mathematical checker](solver_code/source/publication_check.py) · [Source manifest](solver_code/source_manifest.json)

A complete executable pricing policy and a rational all-policy global interval with the actual certified gap for each instance.

For a template submission, put the solver’s native result object inside `decisions`, including any case-specific policy or certificate fields. The instance hash identifies the exact input file.

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

Large instances increase the inventory of one selling horizon. For each time block, units sold and accumulated grid revenue, the existing 32-level policy assigns one quote and has one policy evaluation equation. The reported bounds enclose the optimum over continuous prices.

<!-- benchmark:paper-citation:start -->
## Paper reference

Omar Besbes, Costis Maglaras (2012). Dynamic Pricing with Financial Milestones: Feedback-Form Policies. *Management Science*. [DOI](https://doi.org/10.1287/mnsc.1110.1513) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->


## Empirical instance

[Data provenance, calibrated inputs, solution and independent verification](empirical_data/empirical_01/README.md)
