# General-choice finite-horizon revenue-management DP

## Scenario and background

An airline manages the remaining seats on a single flight leg over a finite selling horizon. Several fare products share the same inventory. Each product combines a fixed fare with its associated eligibility restrictions. Customers may change their purchase choices when the available products change, including choosing a higher or lower fare or making no purchase. The airline therefore controls which subset of products is offered at each remaining-time and remaining-inventory state.

There is at most one customer arrival per period. A purchase consumes one inventory unit and earns the selected product's fare; no sale leaves inventory unchanged. Time runs backward toward the sales deadline. The aim is to maximize expected revenue from the remaining selling periods. There is no terminal salvage revenue or terminal cost.

The selected model is the complete nondominated-set dynamic program. Its offered sets are constructed from the general choice probabilities, rather than supplied as an arbitrary action list. Specialized choice models, estimation procedures, and nested-allocation implementations are outside this formulation.

## Sets and indices

- `N` is the set of fare products, indexed by `j` from one through `n`. Outcome zero means no purchase and is not a member of `N`.
- `S` denotes any subset of `N`. The underlying offered-set family includes every subset, including the empty set and the full set.
- `S_k` denotes the nondominated offered set at position `k`. The family contains every nondominated subset, has cardinality `m`, and is indexed from one through `m`.
- `t` is the integer number of remaining selling periods, from zero through `T`. Zero denotes the sales deadline.
- `x` is the integer number of remaining inventory units, from zero through `C`.
- Interior states have `t` from one through `T` and `x` from one through `C`. The positive-time zero-inventory boundary, the positive-inventory deadline boundary, and their shared corner are separate parts of the state grid.

## Parameters and computed quantities

`n` is a positive integer giving the number of products. `C` and `T` are nonnegative integers giving inventory capacity and horizon length. No particular numerical capacity, horizon, or product count is imposed.

`r_j` is the finite, time-independent fare for product `j`. Fares are nonnegative and indexed in nonincreasing order. Product labels must remain consistent between fares and choice probabilities.

`\lambda` is the probability of an arrival in each period. It is constant over time and can take any value from zero through one, including both endpoints.

`P_j(S)` is the probability that an arriving customer purchases product `j` when offered `S`. `P_0(S)` is the corresponding no-purchase probability. These are fixed, finite probabilities depending only on the current offered set. They do not depend on time, the seller's policy, other customers' strategies, or purchase history. No additional regularity, nesting, or monotonicity across offered sets is required.

For each offered set, the unconditional probability of a sale of product `j` is obtained by multiplying `\lambda` by `P_j(S)`. The unconditional no-sale probability is obtained by adding the probability of no arrival to the product of `\lambda` and `P_0(S)`. Thus no sale includes both an absent customer and an arriving customer who buys nothing.

`Q(S)` is the conditional probability of any purchase from `S`. `R(S)` is its conditional expected revenue. Both are derived from the choice table, and neither contains the arrival factor. The empty set has zero purchase probability and zero expected revenue. For any subset, `Q(S)` lies between zero and one, while `R(S)` lies between zero and the highest fare multiplied by `Q(S)`.

`m` is the number of subsets retained by the exact nondominance construction. It is at least one and cannot exceed the number of underlying subsets. `Q_k` and `R_k` are the derived purchase and revenue coefficients for `S_k`; they are not independently selected inputs.

`V_t(x)` is the maximum expected revenue obtainable in the remaining periods, beginning with period `t` and ending with period one, when `x` units remain. `\Delta V_{t-1}(x)` is the marginal value of one inventory unit in the preceding value table. These quantities are recursively computed outputs, not independent controls or freely supplied parameters. `V_0(0)` is a fixed derived boundary output whose value is zero.

A complete finite input encoding stores a choice-probability row for every subset. A subset is identified by an integer mask formed by adding the power of two with exponent one less than each included product's index. Object keys use the canonical decimal mask representation without leading zeros. Each row contains the no-purchase probability first, followed by the probabilities for all products in index order. The empty-set row assigns probability one to no purchase and zero to every product. Aggregate tables, the complete ordered nondominated family, indexed coefficients, and the terminal corner must be constructed from, or validated against, the primary inputs.

## Construction of the complete nondominated family

In this construction only, `T` denotes a candidate subset of `N`, rather than the horizon length. `\alpha(S)` denotes a weight for each underlying subset `S`. All weights are nonnegative, and their total over every subset of `N` is one. They describe a convex mixture used to assess dominance; they are not period-by-period offering decisions.

The mixture purchase probability is obtained by weighting each `Q(S)` by `\alpha(S)` and adding across all subsets. Its expected revenue is obtained by weighting each `R(S)` in the same way.

A candidate `T` is dominated if at least one such mixture satisfies either of the following alternatives:

- The mixture purchase probability is no greater than `Q(T)`, and its expected revenue is strictly greater than `R(T)`.
- The mixture purchase probability is strictly less than `Q(T)`, and its expected revenue is at least `R(T)`.

Retain a candidate exactly when neither alternative holds. This requires considering all subsets and all convex mixtures. Retain the empty set and every distinct nondominated subset, including different subsets with identical purchase and revenue coefficients. Do not remove sets through an additional strongly-nondominated filter.

An exact construction can use two optimization tests per candidate. The first maximizes mixture revenue subject to mixture purchase probability being no greater than the candidate's; domination occurs if the optimum strictly exceeds the candidate's revenue. The second minimizes mixture purchase probability subject to mixture revenue being at least the candidate's; domination occurs if the optimum is strictly below the candidate's purchase probability. Both tests use the nonnegative, normalized weights described above. These tests are preprocessing, not replacements for the revenue-management objective. Strict comparisons must not be replaced by an arbitrary positive tolerance.

Order the retained sets by nondecreasing purchase probability. Their revenues must also be nondecreasing in this order. Ties are allowed. An ordering of tied records does not impose a policy tie-breaking rule. Set inclusion is not required between successive actions.

The supporting characterization uses a positive scalar `v` and considers maximizing revenue after subtracting `v` times purchase probability. Here `v` is a supporting value, not an additional dynamic-programming control. Its printed optimization uses proper subsets, while the operative dominance definition uses all subsets of `N`; the latter determines the action family, including consideration of the full set.

## Decision variables

`k` is the integer offered-set decision at each interior state. It selects one `S_k` from the complete nondominated family. The same symbol represents a separate decision for every state, not a single action shared across the horizon or inventory levels. Any maximizing index is allowed.

## Objective

At each interior state, maximize over `k` from one through `m`. For each candidate action, multiply `Q_k` by `\Delta V_{t-1}(x)` to obtain the expected capacity opportunity cost conditional on arrival. Subtract that amount from `R_k`, multiply the result by `\lambda`, and add `V_{t-1}(x)`. The largest resulting value is `V_t(x)`.

This objective balances immediate expected revenue against the future value of capacity. It is optimized separately at every state; objectives are not added across states. The continuation term `V_{t-1}(x)` may be ignored when identifying a maximizing action because it is common to all actions, but it must be included when computing the state value. Starting from full capacity and the full horizon, the resulting expected revenue is represented by `V_T(C)`.

## Constraint families

### Action domain

For every `t` from one through `T` and every `x` from one through `C`, `k` must be an integer from one through `m`. It selects exactly one member of the constructed complete family at that state.

### Bellman recursion

For every interior state, `V_t(x)` must equal the largest statewise objective value over all admissible `k`. For each action, use `R_k`, `Q_k`, `\lambda`, `\Delta V_{t-1}(x)`, and `V_{t-1}(x)` in the calculation described under the objective. Evaluate states in increasing `t`, using already computed continuation values and the boundary values. This defines the optimal value table and an optimal offered-set decision at every interior state.

### Zero-inventory boundary

For each `t` from one through `T`, `V_t(0)` is zero. No revenue can be earned when inventory is exhausted. This boundary's index range excludes the deadline corner.

### Deadline boundary

For each `x` from one through `C`, `V_0(x)` is zero. No selling periods remain at the deadline. This boundary's index range excludes zero inventory.

### Value-definition-derived corner closure

At the joint deadline and zero-inventory state, `V_0(0)` is zero. This corner is omitted from the printed boundary ranges but follows from the value function's meaning: there are no remaining earning periods, so every policy earns zero remaining revenue, and expectation and maximization preserve zero. It is recorded separately as a derived closure, not as a freely chosen boundary or an additional terminal payoff.

### Marginal-value definition

For every interior-state index pair, obtain `\Delta V_{t-1}(x)` by subtracting `V_{t-1}(x-1)` from `V_{t-1}(x)`. It measures the continuation value of retaining one additional inventory unit. It is computed rather than optimized. Do not require it to be strictly positive. In particular, `\Delta V_0(1)` uses the derived corner `V_0(0)`.

### Fare ordering

Across products indexed from one through `n`, the fares `r_j` must be nonnegative and nonincreasing with the product index. Equal fares are permitted. This validates the input fare vector and fixes the meaning of the product ordering.

### Arrival probability domain

The scalar `\lambda` must lie between zero and one, inclusive. This validates the arrival probability and permits both no arrivals and a certain arrival each period. Strict positivity is not required.

### Unavailable-product probabilities

For every underlying subset `S` and every product `j` in `N` that is absent from `S`, `P_j(S)` must be zero. Customers cannot purchase unavailable products.

### Choice-probability domains

For every underlying subset `S`, every product probability `P_j(S)` with `j` in `N`, and the no-purchase probability `P_0(S)`, must lie between zero and one, inclusive. These are probability-domain conditions on the input choice table.

### Choice normalization

For every subset `S`, adding `P_j(S)` across the products included in `S` and then adding `P_0(S)` must give one. Conditional on arrival, the customer therefore either buys one available product or makes no purchase.

### Purchase aggregate

For every subset `S`, `Q(S)` must equal the total of `P_j(S)` across products included in `S`. It must also equal one minus `P_0(S)`. This defines the conditional purchase probability without incorporating `\lambda`.

### Revenue aggregate

For every subset `S`, calculate `R(S)` by multiplying each offered product's `P_j(S)` by its fare `r_j` and adding these contributions across the products in `S`. This defines conditional expected revenue without incorporating `\lambda`.

### Indexed purchase coefficients

For each `k` from one through `m`, `Q_k` must equal `Q(S_k)`. This links the action's purchase coefficient to its actual constructed offered set.

### Indexed revenue coefficients

For each `k` from one through `m`, `R_k` must equal `R(S_k)`. This links the action's revenue coefficient to its actual constructed offered set.

### Purchase ordering

Across `S_k` in increasing index order from one through `m`, `Q(S_k)` must be nondecreasing. Equal purchase probabilities are permitted. This orders the complete nondominated action family without requiring set inclusion.

### Revenue ordering

Across the same ordered family, `R(S_k)` must also be nondecreasing. Equal revenues are permitted. This validates the revenue ordering corresponding to the purchase ordering.

## Scope and boundary qualifications

No greatest-index tie-breaking rule, policy-monotonicity constraint, nested-set requirement, or strict-positive-marginal-value condition is imposed. When `\lambda` is zero, every retained action has the same statewise objective. This is not a counterexample to the source proposition: its exclusion of dominated sets assumes a strictly positive marginal value. With zero arrivals and the zero-revenue boundary derived from no remaining selling periods, marginal values are zero, so the proposition's zero-marginal-value case applies. The complete nondominated family remains available, and zero arrival probability is not excluded.

Zero marginal values are permitted because an optimal nondominated action still exists in that case. The complete family is retained even when several actions have identical coefficients. Each state's expected revenue is nonnegative and cannot exceed the highest fare multiplied by the smaller of its remaining period count and remaining inventory count. This is a consequence of the revenue interpretation, not an extra decision restriction. Synthetic generation settings, resource budgets, numerical tolerances, and optional solver encodings do not alter the mathematical model.
