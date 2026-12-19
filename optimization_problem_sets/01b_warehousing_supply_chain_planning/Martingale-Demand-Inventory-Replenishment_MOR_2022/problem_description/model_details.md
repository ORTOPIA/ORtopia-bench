# MAR minimax inventory control: Problem (2.4)

## Scenario and formulation

An inventory manager makes replenishment decisions over a finite planning horizon. Each period begins with an order, followed by demand. Unsatisfied demand is backlogged into the next period. Inventory remaining after demand incurs a holding cost, while unmet demand incurs a backorder cost.

The joint demand distribution is uncertain. The manager knows a common demand bound and a common marginal mean, and assumes that demand follows a martingale: conditional on the entire observed demand history, the expected demand next period is the most recently realized demand. This setting incorporates changing demand information while protecting against misspecification of the joint distribution.

The selected formulation optimizes a complete inventory policy against the worst admissible joint demand law. It uses the bounded policy family `\Pi` and the martingale ambiguity set `\mathbf{MAR}_T` throughout.

## Sets, indices, and notation

- `\mathbb{Q}` denotes the rational numbers, `\mathbb{Q}^{+}` the strictly positive rational numbers, and `\mathbb{R}` the real numbers.
- `[1,T]` is the set of integer periods from one through `T`. The index `t` identifies a period. `[1,T-1]` indexes inventory transitions, and `[2,T]` indexes later action rules and martingale conditional-mean restrictions. Both latter sets are empty when `T` is one.
- `[0,U]` is the closed real interval from zero through `U`. `[0,U]_{\mathbb{Q}}` contains every rational number in that interval, including both endpoints. It is a countably infinite domain, not a finite demand grid.
- `[0,U]_{\mathbb{Q}}^s` contains all demand histories of length `s`, where `s` ranges from zero through `T`. Each coordinate belongs to `[0,U]_{\mathbb{Q}}`. The length-zero domain contains only the empty history.
- For a vector `\mathbf{x}`, `\mathbf{x}_{[s]}` denotes its first `s` coordinates. The notation `\mathbf{x}_{[t_1,t_2]}` denotes its coordinates from position `t_1` through position `t_2`, inclusive. The symbols `t_1` and `t_2` identify the endpoints of that segment.
- `\mathbf d` denotes a realized demand history of the length specified by the relevant rule. Its period demand is `d_t`, and `\mathbf d_{[t-1]}` is its prefix through the preceding period. `D_t` is the random demand in period `t`; `D_{[t]}` and `D_{[t-1]}` denote the corresponding random histories. `D^Q` denotes a random variable or vector distributed according to `Q`.
- `\hat\Pi` is the inherited family of deterministic, measurable, rational-valued policies with a constant first action and nonnegative orders at every admissible history. This family alone does not impose post-order inventory bounds of zero and `U`.
- `\Pi` is precisely the subset of `\hat\Pi` whose post-order inventory is between zero and `U`, inclusive, in every period and at every bounded rational history.
- `\mathfrak M(\mu)` is the one-period ambiguity set of probability measures carried by `[0,U]_{\mathbb{Q}}` with mean `\mu`. Atom probabilities are real numbers and need not be rational. Support may be infinite. For a rational demand value `q` in `[0,U]_{\mathbb{Q}}`, `\mathfrak M(q)` denotes the same type of ambiguity set with mean `q`.
- `\mathbf{MAR}_T` is the set of joint probability measures carried by `[0,U]_{\mathbb{Q}}^T` whose demand sequence is a martingale and whose marginal distribution in every period belongs to `\mathfrak M(\mu)`. `\mathbf{MAR}` is the same set with the horizon omitted from its name. No independence, product-measure, finite-support, or prescribed branching restriction is imposed.

## Parameters

- `T` is the positive integer number of planning periods.
- `U` is the strictly positive rational upper bound on demand and on operative post-order inventory.
- `b` is the strictly positive rational backorder cost per unit, common to all periods.
- `x_0` is the fixed initial inventory before the first order. It is rational and lies between zero and `U`, including both endpoints. It is not an optimized initial action.
- `\mu` is the fixed marginal mean demand in every period. It is rational and lies between zero and `U`, including both endpoints.
- `1` is the normalized holding-cost coefficient per unit in every period. It is fixed rather than an adjustable parameter.

No particular numerical horizon, demand bound, backorder cost, initial inventory, or marginal mean is prescribed beyond these domains.

## Decisions and derived quantities

The outer decision `\pi` is an entire policy belonging to `\Pi`. Its components are the action rules `x_t^\pi`, one for each period in `[1,T]`. Each rule specifies post-order inventory at the beginning of the period, before the current demand is observed. The symbol `x_t` denotes the same inventory quantity in generic notation. Policy actions are rational quantities; they are not unrestricted real-valued decisions.

The inner decision `Q` is the adversarial joint demand probability measure belonging to `\mathbf{MAR}_T`. It is chosen for a given outer policy. Its real-valued atom probabilities are decision quantities indexed by all complete histories in `[0,U]_{\mathbb{Q}}^T`, rather than fixed scenario inputs.

The symbols `x_0^\pi` and `y_1^\pi` are aliases for the fixed initial inventory. The quantity `y_{t+1}^\pi` is inherited inventory before the next order and may be negative because demand is backlogged. The function `C` defines a single-period cost; `C_t` is the generic realized period cost, and `C_t^\pi` is the period cost induced by policy `\pi`. These states and costs are derived quantities, not independent decision variables or input data.

## Objective

For each policy `\pi` in `\Pi`, evaluate the expected total of `C_t^\pi` over all periods `t` in `[1,T]` under a joint law `Q`. Take the supremum of that expected total over every `Q` in `\mathbf{MAR}`. Then take the infimum of the resulting worst-case expected cost over all policies in `\Pi`.

This order makes the policy protect against an adversarial demand law. The law is not jointly minimized with the policy. The infimum and supremum wording does not require an assumption that either extremum is attained. Costs are finite because the horizon, demand, and operative post-order inventory are bounded.

## Constraints and defining relations

### Policy composition

The decision `\pi` consists of exactly the action rules `x_t^\pi` indexed by all periods `t` in `[1,T]`. The rules are components of one policy, rather than additional independent copies of the policy.

### Constant rational first action

In period one, `x_1^\pi` must be a rational constant. No demand has been observed when this action is chosen. Any notation that supplies an empty-history argument or a dummy rational argument to this first rule denotes the same constant and does not allow the first action to vary.

### History-dependent rational action maps

For every period `t` in `[2,T]`, `x_t^\pi` must be a deterministic, measurable map from `[0,U]_{\mathbb{Q}}^{t-1}` into `\mathbb{Q}`. Its input is the complete preceding demand history, and its output is the current post-order inventory. It cannot depend on current or future demand or on additional action randomization. Every such rational history is in its domain, including histories assigned zero probability by a particular `Q`; no parametric or finite-table policy restriction is imposed.

### Initial inventory identity

At the initial state, both `x_0^\pi` and `y_1^\pi` denote the fixed parameter `x_0`. They introduce neither a separate choice of initial inventory nor a separate pre-order state parameter.

### Initial nonnegative order

In period one, `x_1^\pi` must be at least `x_0`. The first order is the increase from initial inventory to first-period post-order inventory, so this restriction prevents an order from removing inventory.

### Inherited inventory definition

For each period `t` in `[1,T-1]` and every history `\mathbf d` in `[0,U]_{\mathbb{Q}}^t`, obtain `y_{t+1}^\pi` by subtracting realized demand `d_t` from the action prescribed by `x_t^\pi` at the prefix `\mathbf d_{[t-1]}`. This is the inventory carried into the following period before ordering. A negative value records backlogged demand.

### Subsequent nonnegative orders

For each period `t` in `[1,T-1]` and every history `\mathbf d` in `[0,U]_{\mathbb{Q}}^t`, the next action `x_{t+1}^\pi` evaluated at that history must be at least the inherited inventory `y_{t+1}^\pi` at the same history. The amount ordered is the increase from inherited inventory to post-order inventory and must be nonnegative. This restriction applies even when the history has zero probability under the chosen `Q`.

### Operative bounded post-order actions

For every period `t` in `[1,T]` and every complete demand vector `\mathbf d` in `[0,U]_{\mathbb{Q}}^T`, the value prescribed by `x_t^\pi` at `\mathbf d_{[t-1]}` must lie between zero and `U`, inclusive. Together with rational-valued action rules, this places every operative action in `[0,U]_{\mathbb{Q}}`. These universal bounds distinguish `\Pi` from `\hat\Pi`; they do not require inherited pre-order inventory to be nonnegative.

### Nonnegative atom probabilities

For every complete demand vector `\mathbf d` in `[0,U]_{\mathbb{Q}}^T`, the probability mass assigned to it by `Q` must be a nonnegative real number. Rational demand support does not require rational probabilities. Together with probability normalization, this also bounds every atom probability by one.

### Probability normalization on the rational demand domain

For the single joint law `Q`, the total probability mass assigned to all vectors in `[0,U]_{\mathbb{Q}}^T` must be one. This aggregation covers the entire countable rational demand domain without truncation, so the law assigns full probability to that domain.

### Joint support restriction

The support of `Q` must be contained in `[0,U]_{\mathbb{Q}}^T`. Here support means the set of rational vectors with strictly positive atom probability, rather than the topological closure of that set. Support may contain infinitely many atoms. Every demand coordinate is therefore rational and between zero and `U`, inclusive.

### Marginal mean restrictions

For every period `t` in `[1,T]`, the expectation of `D_t` under `Q` must equal `\mu`. Combined with the support and probability requirements, this places each period's marginal distribution in `\mathfrak M(\mu)`. The restriction concerns unconditional marginal means; it does not set every conditional mean to `\mu`.

### Martingale restrictions

For every period `t` in `[2,T]`, the conditional expectation of `D_t` under `Q`, given the entire history `D_{[t-1]}`, must equal the preceding realized demand `D_{t-1}` almost surely under `Q`. Equivalently, at every history with positive probability, the conditional demand law belongs to `\mathfrak M(D_{t-1})`.

Conditional probabilities at such a history are obtained by dividing the probability of the extended prefix by the probability of the conditioning prefix; prefix probabilities aggregate all remaining suffixes. At histories with zero probability, no division-by-zero convention or additional conditional-law restriction is imposed. The conditional law may otherwise depend on the full history. Neither independence nor dependence only on the latest demand is required. When `T` is one, there are no martingale conditional-mean restrictions.

### Positive-part definition

For any scalar `z` in `\mathbb{R}`, `z_+` is `z` when `z` is positive and is zero otherwise. This operation extracts a nonnegative excess for cost calculation and is not an independent decision.

### Negative-part definition

For any scalar `z` in `\mathbb{R}`, `z_-` is the magnitude of `z` when `z` is negative and is zero otherwise. It records the nonnegative magnitude of a deficit and is not an independent decision.

### Single-period cost definition

The function `C` takes scalar real arguments `x` and `d`, representing post-order inventory and demand. Charge `b` per unit by which `d` exceeds `x`, with no backorder charge when it does not. Also charge the normalized holding coefficient `1` per unit by which `x` exceeds `d`, with no holding charge when it does not. The cost is the total of those two charges. In the operative model, both arguments belong to `[0,U]_{\mathbb{Q}}`.

### Generic realized period cost

For every period `t` in `[1,T]`, `C_t` is the total of the backorder charge at rate `b` on demand `D_t` exceeding post-order inventory `x_t`, and the unit holding charge on `x_t` exceeding `D_t`. Each charge uses only the positive excess in its stated direction. This is a derived random cost, including in the final period.

### Policy-specific period cost

For every period `t` in `[1,T]`, evaluate `x_t^\pi` at the observed history `D_{[t-1]}` and use that action together with current demand `D_t` as the two arguments of `C`. The result is `C_t^\pi`, a function of the history `D_{[t]}`. This derived cost is the quantity aggregated in the minimax objective; its abbreviated notation suppresses its history dependence.

## Formulation scope

Under the stated initial-inventory and demand bounds, every policy in `\hat\Pi` has a counterpart in `\Pi` whose cost is no greater in every period on every admissible complete demand history. This justifies the bounded-policy selection and is not an additional decision constraint.

The formulation retains all admissible rational-valued measurable policies and all joint laws in `\mathbf{MAR}_T`. A finite demand grid, restricted policy family, independent-demand model, or prescribed finite support would change these decision sets.

This is an infinite-dimensional minimax formulation. Arbitrary action functions, rational action membership, and countably many possible probability coordinates are not directly represented by finite continuous-variable Gurobi models. An exact solution method exists for the same mathematical problem, but a complete exact finite Gurobi construction and an independently validated executable implementation are not established. No numerical instance validation or solver execution is asserted.

## Scope of the published instances

The published instances vary the horizon between 5 and 35 periods. Their initial inventories and common demand means are given independently. For each input the reported value is the full martingale minimax value of (2.4). The exact policy covers every admissible rational demand history. The worst-case conditional laws and their support follow from the paper’s policy and value theorems.

Rational primitives, positive horizon, holding cost one, positive bound and backlog charge, initial inventory and common mean within the bound. The default theorem implementation checks up to 256 periods subject to arithmetic resources. Supply the full source-theorem policy and conditional demand-law tables plus an exact rational value.
