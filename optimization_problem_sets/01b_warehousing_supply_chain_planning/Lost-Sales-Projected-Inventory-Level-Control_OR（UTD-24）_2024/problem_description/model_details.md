# Optimal projected inventory-level policy for a lost-sales inventory system

## Scenario

A firm reviews inventory at the start of each period. It receives the replenishment due that period, observes its inventory and outstanding orders, and places an order with a fixed lead time. Demand is then filled from available stock. Unfilled demand is lost, and stock left at the end of the period carries over to the next period. The firm chooses a single target for the inventory it expects to have when each new order arrives. It seeks the target that minimizes the long-run expected cost of holding stock and losing sales.

## Sets and indices

- `\mathbb{N}_0` contains zero and all positive integers. The index `t` identifies a review period. Each order is indexed by its arrival period.
- `T` ranges over the members of `\mathbb{N}_0` at or after the lead time `\tau`. Each averaging window begins in period `\tau` and ends in period `T`. Both endpoints count, including when the window contains just one period.
- `\mathbb{R}_+` is the set of nonnegative real quantities. `\mathbb{R}_+^{\tau}` is the stated review-state space. For a positive lead time it has one coordinate per period of lead time.
- `X[a,b]` denotes the total of a period-indexed quantity `X` from period `a` through period `b`, inclusive. This convention applies to demand, available inventory, ending inventory, receipts and lost demand. `c[a,b]` uses the same convention for cost.

## Parameters

- `\tau` is a fixed, nonnegative integer lead time, measured in periods, with no specified upper bound. An order placed at review `t` arrives at the start of the period `\tau` periods later. The zero-lead-time boundary is described under the review-state definition.
- `F` is the common cumulative distribution function of one-period demand. At a threshold `x`, it gives the probability that a generic demand `D` is at most `x`. The period demands `D_t` are independent draws from this law. `\mu` is the finite mean of `D`, determined by `F`.
- `h` is the finite, strictly positive cost of holding one unit of ending inventory for one period. `p` is the finite, strictly positive penalty for one unit of lost demand.

Three earlier demand encodings illustrate members of the finite-mean class. A Poisson law uses a positive rate, which is also its mean. A geometric law specifies its first support point, either zero or one, and a mean strictly above that point. Its success probability is the reciprocal of one plus the excess of the mean over the first support point. A finite mixed Erlang law specifies a positive mean per exponential phase and a nonempty list of nonnegative phase-count probabilities totaling one. List positions start at zero. Conditional on the count, demand is the total of that many independent exponential phases, with zero demand for a count of zero. Mean demand is the expected count times the phase mean. In every case the model uses the full specified law.

## Decision variable and policy

`U` is the sole independent decision. It is a continuous scalar chosen before operations begin and held fixed across reviews and demand realizations. Orders may also be real-valued when demand is integer-valued. For a policy `\mathrm{A}`, the review rule `\mathrm{A}_t` maps the observed state `\mathbf{x}_t` to a nonnegative order. In this optimization, choosing `U` selects the policy `\mathrm{P}^{U}` and fixes its review rule `\mathrm{P}^{U}_t`. The rule and realized demands then determine all orders, inventories, losses and costs.

## Objective

Minimize the cost rate `C` of policy `\mathrm{P}^{U}` over all admissible targets. `U^*` denotes any minimizing target. In each period `t`, the realized charge `c_t` comprises the holding charge at rate `h` on ending inventory `J_t` and the lost-sales charge at rate `p` on lost demand `L_t`. For each endpoint `T`, divide cumulative cost `c[\tau,T]` by the number of periods in the inclusive window and take the expectation over demand. The cost rate is the limit superior of these expected period averages as `T` tends to infinity through the admissible endpoints.

Equation (31) gives the objective directly in terms of the target and lost demand. Start with the holding rate `h` applied to `U` and subtract the same rate applied to mean one-period demand `\mu`. To this amount add the long-run lost-demand rate multiplied by the sum of `h` and `p`. To obtain the lost-demand rate, take cumulative lost demand `L[\tau,T]` under `\mathrm{P}^{U}`, divide by the number of periods from `\tau` through `T` inclusive, take the expectation, and then take the limit superior as `T` tends to infinity. The resulting objective is convex in `U`. For a positive lead time and the nonnegative demand laws described above, a zero target leaves all demand unfilled, so its cost rate is the penalty `p` applied to `\mu`.

## Constraints and process definitions

### Projected inventory-level domain

The scalar `U` may be any member of `\mathbb{R}_+`, including zero, with no upper bound. This is the sole feasibility restriction on the independent decision. The following rules determine the process whose cost is minimized.

### Review-state definition

At every review `t` in `\mathbb{N}_0`, for a positive `\tau`, the first coordinate of `\mathbf{x}_t` is available inventory `I_t` after receipt of `q_t`. The remaining coordinates list, in arrival order, all outstanding orders due strictly after the current review and strictly before the order placed now will arrive. With a one-period lead time, `I_t` is the only coordinate.

The stated lead-time domain includes zero. At that boundary the stated space has zero coordinates, yet the state lists `I_t`. This inventory already includes `q_t`, the receipt that the same review would have to prescribe. The first projection also requires `J_{-1}`, whose initial value is unspecified. Evaluation at zero lead time is therefore undefined under these rules.

### Initial state

At review zero, `\mathbf{x}_0` is the zero vector `\mathbf{0}`. Every coordinate of the initial review state starts at zero.

### Initial inventory

Available inventory `I_0` is zero in period zero. This supplies the starting inventory for the first demand realization.

### Initial scheduled receipts

For every period `t` in `\mathbb{N}_0` strictly before `\tau`, the receipt `q_t` is zero. Thus no previously scheduled delivery supplies stock before the order placed at review zero can arrive.

### Lost demand, equation (1)

For every period `t` in `\mathbb{N}_0` and every demand realization, `L_t` is the amount by which `D_t` exceeds `I_t` if demand exceeds available stock, and zero otherwise. These units leave the system unfilled.

### Ending inventory, equation (2)

For every period `t` in `\mathbb{N}_0` and every demand realization, `J_t` is the amount by which `I_t` exceeds `D_t` if stock exceeds demand, and zero otherwise. This is the stock carried forward and charged holding cost.

### Receipt balance, equation (3)

For each period `t` starting with period one and for every realization, add the current receipt `q_t` to the preceding period’s ending inventory `J_{t-1}` to obtain `I_t`. The carried stock is the amount of `I_{t-1}` left after serving `D_{t-1}`. The current receipt is available to serve current demand.

### Conditional projection before receipt

At each review `t` in `\mathbb{N}_0` with a positive lead time, project ending inventory `J_{t+\tau-1}` in the period immediately before the new order arrives, conditional on `\mathbf{x}_t`. Start from `I_t` and add the known receipts due strictly between the current review and the new arrival. Subtract mean demand over the entire lead time, obtained by counting `\mu` once for each intervening demand period. Add back the conditional expected cumulative lost demand over those same periods, because unfilled demand consumes no stock.

The demand and loss window begins with the current period and ends with the period immediately before arrival, both inclusive. Apply equations (1) through (3) through this window using the known receipts, and average over the full joint law of the independent draws from `F`. The new order first enters inventory after this window. With a one-period lead time the intervening receipt total is zero and the loss window consists of the current period alone.

### Projected inventory-level order, equation (4)

At every review `t` in `\mathbb{N}_0`, the rule `\mathrm{P}^{U}_t` prescribes the order `q_{t+\tau}` for receipt at the start of its arrival period. Order the amount by which `U` exceeds the conditional projection of `J_{t+\tau-1}` given `\mathbf{x}_t`. If the projection already meets or exceeds the target, order zero. Equivalently, start from `U`, subtract `I_t`, the known intervening receipts and the conditional expected cumulative lost demand over the lead time, then add mean demand over the lead time. Use the resulting quantity if positive, and zero otherwise. The zero-lead-time limitation above applies to this rule.

If the conditional mean of `J_{\tau-1}` given `\mathbf{x}_0` is at most `U`, the rule makes the conditional mean of post-receipt inventory `I_{t+\tau}` given `\mathbf{x}_t` equal to the target at every review. For positive lead times and the specified nonnegative demand encodings, the zero initialization makes `J_{\tau-1}` zero. Consequently, mean available inventory equals `U` in every arrival period covered by the objective’s averaging window.

## Reference policy and evaluation for the ten published instances

All ten registered cases have one-period lead time, empty initial inventory and independent demand taking 0, 1 or 2 units with the specified probabilities. The original-model policy places a nonnegative continuous order to achieve its fixed projected-inventory target. Three candidate targets are evaluated. For the selected target, rational bounds on the one-step bias residual enclose the infinite-horizon average cost. A separate interval bounds the optimum over all admissible policies. The finite-horizon integer-order model supplies a separate scale result. The mixed-Erlang tail certificate described in the LaTeX source belongs to an earlier demand family.
