# General-demand stochastic dynamic pricing with given initial inventory

## Scenario and model scope

A firm must sell a given inventory before a fixed deadline. Examples include seasonal merchandise, airline seats, cruise cabins, and hotel capacity. Demand is uncertain and responds to the current selling price. The firm adjusts prices as time passes and sales are observed, seeking the greatest expected sales revenue.

The firm operates under imperfect competition, with a given demand function rather than an explicit model of competitors. Demand depends only on the current price, not on previous or anticipated prices. Inventory is given initially, backlogging is prohibited, and sales stop when inventory is exhausted. Unsold inventory has zero salvage value at the deadline. Purchase and production costs are sunk, and changing prices incurs no charge.

The model is a continuous-time stochastic control problem over the full class of admissible non-anticipating pricing policies. Its linked Hamilton–Jacobi characterization describes optimal value. The exponential demand family described below specializes numerical inputs while retaining this complete policy problem.

## Sets and indices

- `[0,t]` is the continuous sales interval, including its endpoints. The index `s` denotes time within this interval. This interval is not a time grid.
- `\mathbb{N}_0` is the domain of nonnegative integer inventory arguments.
- `\mathcal I_n` contains every integer inventory state from zero through the given initial inventory `n`.
- `\mathcal I_n^0` is the zero-inventory partition of `\mathcal I_n`, containing only zero.
- `\mathcal I_n^+` contains every strictly positive state in `\mathcal I_n`. It is empty when initial inventory is zero.
- `\mathcal H_s` is the space of observed sales histories available at time `s`. A history records an ordered finite list of unit-sale event times observed by that time, with at most `n` events. For positive inventory and a positive horizon, the complete history space is uncountable.
- `\mathcal P` contains all finite nonnegative prices together with the distinguished null price `p_\infty`. There is no finite price cap or price grid.
- `\Lambda` is the exact image of `\mathcal P` under the given demand function. It contains zero and no unattainable demand rates.
- `\mathcal U` is the class of all non-anticipating pricing policies satisfying the inventory limit and the pointwise price and intensity restrictions. It is not a finite collection or a prescribed finite-dimensional policy family.

The symbol `p` denotes a candidate price, including the finite held price used in the local demand description. The symbol `\lambda` denotes a candidate intensity. In value functions, `n` denotes an inventory argument and `t` denotes a duration remaining. For a particular instance, the initial values determine the reachable inventory states and the longest remaining duration considered.

## Parameters and defined quantities

The initial inventory `n` is a given nonnegative integer measured in items. The initial horizon `t` is given, strictly positive, and finite. Zero duration is also included as a boundary argument of the value functions. Neither initial inventory nor the initial horizon is a decision.

The given regular demand function `\lambda(\cdot)` maps a current price to a demand intensity, measured in potential unit sales per unit time. Its evaluation at price `p` is denoted by `\lambda(p)`. Demand is non-increasing in price, and allowable prices and their corresponding intensities have a one-to-one correspondence. The inverse demand function `p(\lambda)` gives the unique price corresponding to an allowable intensity.

The null price `p_\infty` is a distinguished action that turns demand off and may be positive infinity. As price approaches this null price, both demand intensity and price multiplied by demand intensity tend to zero. The action corresponding to zero intensity is the null price; a finite price of zero is not generally a stop-selling action.

The revenue-rate function `r(\lambda)` gives intensity multiplied by its corresponding inverse-demand price. It is continuous, bounded, and concave, and tends to zero as intensity tends to zero. Its value at zero is the continuous zero extension, without evaluating zero multiplied by an infinite price.

The scalar `\lambda^*` is the smallest nonnegative intensity attaining the maximum revenue rate, and this least maximizer is finite. The nonnegative-rate language in this definition does not enlarge `\Lambda` or define inverse demand outside its attainable domain. This scalar is distinct from the state-dependent optimal intensity `\lambda^*(n,t)`.

The process `N_s` counts cumulative realized sales through time `s`. It is induced by the policy rather than independently supplied or optimized. The symbol `dN_s` denotes its event-level counting differential: a sale contributes one item, while no sale contributes nothing. A count over a finite interval can include several sales. The operator `E_u` denotes expectation under the probability law induced by policy `u` and its controlled sales process.

The function `J_u(n,t)` is the expected revenue associated with a specified policy. The function `J^*(n,t)` is the optimal expected revenue. Both are defined by the objective and constraints below; neither is an independently supplied numerical input. The symbol `u^*` denotes an admissible policy attaining the optimum, if such a policy is identified. The symbol `\lambda^*(n,t)` denotes an allowable intensity attaining the linked Hamilton–Jacobi supremum at a given inventory and remaining duration.

The symbol `\delta` denotes a positive short interval used in the local demand description. The symbol `\Delta_\delta N_s` denotes the number of sales during that interval, obtained by subtracting the count at its beginning from the count at its end. The symbol `o(\delta)` denotes an unspecified remainder whose ratio to the interval length tends to zero as the interval shrinks. Separately, `\delta t` denotes the positive short time increment in the informal optimality derivation, and `o(\delta t)` has the corresponding negligible-relative-to-increment meaning. These are asymptotic quantities, not chosen numerical time steps or input tolerances.

## Supported exponential input specialization

The specified numerical input family uses a finite, strictly positive demand scale `a`. For a finite nonnegative price `p`, `\lambda(p)` is obtained by multiplying `a` by the natural exponential of the negative price. The null price `p_\infty` is positive infinity for this family and produces exactly zero intensity.

For this specialization, `\Lambda` is the complete closed interval from zero through `a`. At a positive allowable intensity, `p(\lambda)` is the natural logarithm of the entire ratio obtained by dividing `a` by that intensity. At zero intensity, inverse demand returns the null action. The revenue rate `r(\lambda)` at a positive allowable intensity is that intensity multiplied by the same natural logarithm; at zero it is exactly zero. The scalar `\lambda^*` is `a` divided by the natural exponential of one, and the maximum revenue rate has the same numerical value in consistent units.

Evaluation must respect these domains. Negative finite prices, intensities outside `\Lambda`, and nonpositive or nonfinite values of `a` are invalid. The zero-intensity case must be handled before division or logarithm evaluation. The infinite null price is represented as a distinguished action, not treated as an ordinary finite numerical price. Numerical rounding or underflow does not redefine the mathematical demand image or null action.

These relationships specify one supported input family. They neither impose the exponential law on every regular demand function nor restrict the decision policies to fixed prices or sampled controls. Numerical generation ranges and inventory tiers are not universal mathematical restrictions.

## Decision variables

The decision `u` is an entire non-anticipating policy, indexed by continuous time `s` in `[0,t]` and the available history in `\mathcal H_s`. It selects the price process `p_s`, whose actions belong to `\mathcal P`.

The controlled intensity `\lambda_s` is an equivalent representation of the same decision through the given demand function. It belongs to `\Lambda` and is not an independent second control. For exponential inputs, its allowable values extend from zero through `a`, including both endpoints. The scalar `\lambda^*` is not an upper bound imposed on all admissible controls.

The inventory-state collection is finite for a given instance, but the policy, time, and history domains remain infinite-dimensional. No exact finite native Gurobi formulation is specified for this complete problem.

## Objective

Maximize expected total sales revenue over every policy `u` in `\mathcal U`. For the given initial inventory `n` and horizon `t`, the resulting supremum is `J^*(n,t)`.

To evaluate a candidate policy, accumulate the selected sale price `p_s` at every realized unit-sale event recorded by `dN_s` throughout `[0,t]`, then apply the policy-induced expectation `E_u`. This gives `J_u(n,t)`. The objective includes no salvage proceeds, purchase or production charges, or price-change costs. At zero time or zero inventory, the relevant value is zero. A policy denoted by `u^*` must actually attain this supremum; the notation alone does not assert that a policy has been computed.

## Constraint families

### Non-anticipation

The entire policy `u` must belong to `\mathcal U`. At every time `s` in `[0,t]`, its price or equivalent intensity choice may depend on information available in `\mathcal H_s`, but not on future sales. This applies throughout the policy, without restricting admissible decisions to fixed prices, a finite parameterization, or policies depending only on the current inventory state.

### Inventory limit

Under the probability law induced by each admissible policy `u`, the total number of realized unit sales accumulated from `dN_s` over `[0,t]` must not exceed the given initial inventory `n`, with probability one. Since `N_s` is nondecreasing, this also prevents cumulative sales from exceeding available inventory at an intermediate time. The restriction applies to realized sales, not merely their expectation.

### Price and intensity admissibility

For every time `s` in `[0,t]` and the history on which the decision is based, the selected price `p_s` must belong to `\mathcal P`, and its corresponding intensity `\lambda_s` must belong to `\Lambda`. Admissibility of the price and of its corresponding intensity are equivalent through the demand correspondence. The entire price domain and its exact demand image are retained.

### Demand-control relationship

At every time `s` in `[0,t]`, the intensity `\lambda_s` must be the value of the given demand function at the selected current price `p_s`. Equivalently, the inverse demand function `p(\lambda)` determines the corresponding price from an allowable intensity. This ties the two control representations together and prevents choosing price and demand independently.

### Controlled Poisson sales process

Throughout `[0,t]`, `N_s` starts at zero and is a nondecreasing, integer-valued counting process with unit jumps. Its controlled Poisson intensity is `\lambda_s`, determined by the policy's current price. Each jump is one realized sale. The intensity becomes zero after stock exhaustion. With adaptive control, the probability law is policy-dependent; unconditional independent increments are not an additional assumption.

### Local Poisson increment law

Consider a finite allowable price `p` held over a positive short interval of length `\delta` beginning at time `s`, with the interval contained in `[0,t]` and the stock-exhaustion rule respected. The interval count is `\Delta_\delta N_s`.

As the interval length tends to zero, the probability of exactly one sale is the demand intensity `\lambda(p)` multiplied by the interval length, plus a remainder denoted by `o(\delta)`. The probability of no sale is one minus that first-order intensity contribution, minus a small-order remainder. The probability of more than one sale is itself a small-order remainder. Each such remainder, divided by the interval length, tends to zero; the notation does not specify a common finite-step correction across these statements.

These are local asymptotic probability statements used with the controlled process and inventory stopping mechanism. They are not exact transition probabilities for a chosen finite time step, and they do not limit every finite interval to one sale.

### Stock-exhaustion mechanism

Once `N_s` reaches the initial inventory `n`, the policy must use the null price `p_\infty` and zero intensity `\lambda_s` for the rest of `[0,t]`. If initial inventory is zero, this applies from the start. Consequently, no additional sales or revenue occur after stockout. The final unit sold earns the price selected before exhaustion; the subsequent null action does not change that sale's revenue.

### Policy-revenue definition

For every policy `u` in `\mathcal U`, every positive integer inventory argument `n`, and every positive finite duration `t`, `J_u(n,t)` is obtained by applying `E_u` to the revenue accumulated from actual unit-sale events throughout `[0,t]`. At each event, the contribution is the applicable sale price `p_s`, with the counting differential `dN_s` selecting the event. The null action contributes neither events nor revenue. This defines the policy-dependent objective functional without substituting deterministic demand or a sample-average objective.

### Zero-time policy-revenue boundary

For every admissible policy `u` and every inventory argument in `\mathbb{N}_0`, `J_u(n,t)` is zero when its duration argument is zero. No time remains in which to generate sales revenue, regardless of the stock available.

### Zero-inventory policy-revenue boundary

For every admissible policy `u` and every nonnegative finite duration argument, `J_u(n,t)` is zero when its inventory argument is zero. Without stock, the null action prevents revenue-generating sales throughout the remaining duration.

### Linked Hamilton–Jacobi characterization

For every positive integer inventory argument `n` and every positive finite remaining duration `t`, the derivative of `J^*(n,t)` with respect to remaining duration must equal the supremum of a specified net revenue rate over candidate intensities `\lambda` in `\Lambda`.

For each candidate intensity, start with its immediate revenue rate `r(\lambda)`. Then subtract the candidate intensity multiplied by the difference between the optimal value at the current inventory and the optimal value with one fewer item, both evaluated at the same remaining duration. This difference is the continuation-value loss associated with selling one item. Taking the supremum balances current expected revenue against the value of retaining inventory.

For an instance with initial inventory `n` and horizon `t`, this characterization includes every state in `\mathcal I_n^+` and every positive remaining duration up to the initial horizon. Its reference to one fewer item reaches the boundary partition `\mathcal I_n^0` when current inventory is one. Both optimal-value boundaries below are part of the characterization.

The informal small-interval derivation uses `\delta t`. For each candidate intensity, the first-order one-sale weight multiplies the sum of the sale price `p(\lambda)` and the optimal continuation value with one fewer item after the increment. The first-order no-sale weight multiplies the continuation value with unchanged inventory after the same increment. An additional remainder `o(\delta t)` accounts for terms negligible relative to the increment. Taking the supremum, rearranging, and letting the increment shrink gives the continuous-time characterization; it does not introduce a finite time grid.

Under the stated regular-demand assumptions, the characterization has a unique solution. Intensities `\lambda^*(n,t)` attaining its supremum form an optimal intensity control, with zero intensity at stockout. Applying inverse demand produces corresponding prices. Every such optimal intensity is no greater than the scalar `\lambda^*` over the relevant states and times. This bound is a property of optimal controls, not an added restriction on `\mathcal U`. The supremum formulation is retained. The Hamilton–Jacobi relation characterizes optimal value and attaining controls; it is not an additional feasibility condition imposed on every candidate policy.

### Zero-time optimal-value boundary

For every inventory argument in `\mathbb{N}_0`, `J^*(n,t)` is zero when its remaining-duration argument is zero. This supplies the zero-time boundary for every inventory state in the Hamilton–Jacobi characterization.

### Zero-inventory optimal-value boundary

For every nonnegative finite duration argument, `J^*(n,t)` is zero when its inventory argument is zero. This fixes the optimal value throughout the zero-inventory boundary and closes the characterization for the positive inventory states.
