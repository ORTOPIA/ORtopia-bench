# Dynamic Pricing and Learning with Finite Inventories

## Setting

A seller posts prices for a limited stock of a perishable product over consecutive selling seasons. Hotel bookings are one example. Once a stay date passes, an unsold room can no longer earn revenue for that night. The seller knows how long each season lasts and how much stock it starts with, but knows the demand response to price only up to two unknown parameters. A price affects current revenue, the chance of retaining stock for later periods, and the sales observations available for future pricing. Stock expires at the end of a season, while the seller retains the pricing and sales history across seasons.

## Sets and indices

- `\mathbb N` denotes the positive integers. Global selling periods are indexed by `t`. The index `i` identifies a season when describing the calendar and a global period when counting revenue in the objective. Within a season, `s` indexes selling periods from one through `S`, and `c` indexes integer inventory levels from zero through `C`.
- `[p_l,p_h]` is the closed interval of admissible real prices. Both endpoints are available to the seller.
- `\mathcal H_0` contains only the empty history `\emptyset`. For each positive `t`, `\mathcal H_t` contains every ordered list of `t` admissible prices followed by `t` binary sale indicators. Each group is in chronological order. This full Cartesian product includes histories that a particular strategy and inventory trajectory never reach.
- `B` is the known closed rectangle of demand parameters in `\mathbb R^2`. The attainable predictor interval consists of every predictor obtained by combining a price in `[p_l,p_h]` with a parameter in `B`. Its minimum uses the lower intercept, the lower price coefficient and `p_h`. Its maximum uses the upper intercept, the upper price coefficient and `p_l`. The interval includes both endpoints and every value between them.
- `\mathcal X` is the single-season benchmark state space. It contains every pairing of beginning inventory `c` with selling period `s` in the ranges above. The period immediately after `S` supplies terminal boundary values. `\Pi` contains every stationary deterministic policy that assigns one admissible price to each state in `\mathcal X`, including states with zero inventory.

## Parameters

- `T` is the number of complete seasons counted in the objective, `S` is the number of selling periods in every season, and `C` is the starting inventory for every season. All three are positive integers.
- `p_l` and `p_h` are finite price bounds. The lower bound `p_l` is strictly positive, and the upper bound `p_h` is strictly greater. They also satisfy the two benchmark price assumptions below.
- `\beta` denotes a generic demand parameter. Its coordinates are the intercept `\beta_0` and the price coefficient `\beta_1`, in that order. The lower corner `\beta_l` has coordinates `\beta_{l,0}` and `\beta_{l,1}`. The upper corner `\beta_u` has coordinates `\beta_{u,0}` and `\beta_{u,1}`. Each coordinate ranges between its two finite bounds, inclusively, and each lower bound is strictly below its upper bound. Even the upper price coefficient `\beta_{u,1}` is strictly negative. The common true parameter `\beta^{(0)}` is hidden from the seller. Each of its coordinates lies strictly inside its respective bounds, and the same vector governs every period of every season.
- `h` is the known demand probability function. To obtain its scalar argument `z`, multiply the price by the price coefficient and add the intercept. Throughout the attainable predictor interval, `h` is three times continuously differentiable and log-concave. Its value lies strictly between zero and one, and its derivative `\dot h` is strictly positive. Consequently a higher price lowers the probability of a sale at positive inventory.
- The earlier input encoding supported three link families, each with its derivative determined by `h`. For the logit link, divide the exponential of `z` by one plus that same exponential. Its derivative is the resulting probability times its complement, and any finite predictor endpoints are permitted. The exponential link returns the exponential of `z`, as does its derivative, and requires a strictly negative upper predictor endpoint. The identity link returns `z`, has derivative one, and requires both predictor endpoints to lie strictly between zero and one. The mathematical formulation admits any `h` satisfying the stated conditions. Both corner price assumptions apply in every case.

## Decisions and induced quantities

The seller's decision is `\psi`, a strategy comprising one real-price rule `\psi_t` for each global period. A rule can use the known model inputs and the observed history. The strategy is defined for all positive periods, including those after the revenue horizon. Its class includes rules that depend discontinuously on history and has no prescribed finite parameterization. The posted price `p_t` is the action obtained from the rule. Beginning inventory `c_t` and the binary sale indicator `d_t` are induced by the inventory and demand laws.

In the single-season benchmark, `\beta` is fixed and known. A candidate policy `\pi` belongs to `\Pi` and prescribes the same price whenever a given inventory and selling period recur. The scalar `p` is a candidate price in a statewise maximization, and `\pi_\beta^*` is an optimal policy for that parameter. The policy value `V_\beta^\pi`, optimal value `V_\beta` and marginal inventory value `\Delta V_\beta` measure expected revenue as specified below.

## Objective

Choose `\psi` to maximize total expected sales revenue over the first `T` seasons. The global index `i` counts every one of the `S` periods in each of those seasons exactly once. Period revenue is the posted price `p_i` when `d_i` records a sale and zero otherwise. Apply the expectation `E_\psi` to each period's revenue and add the expectations. This expectation starts with probability one on the empty history and uses the prices chosen by `\psi`, the inventory rules and the demand probabilities at the fixed true parameter `\beta^{(0)}`.

## Constraints and benchmark definitions

### Adaptive strategy domain

For every `t` in `\mathbb N`, `\psi_t` assigns one price in `[p_l,p_h]` to every element of the preceding history space `\mathcal H_{t-1}`. These assignments define `\psi` even at histories that have zero probability under its own actions.

### First price

In the first global period, obtain `p_1` by applying `\psi_1` to `\emptyset`, the sole element of `\mathcal H_0`. The first price therefore uses no preceding observations.

### Subsequent prices

From the second global period onward, obtain `p_t` by applying `\psi_t` to all earlier posted prices in chronological order followed by all earlier recorded sale indicators in chronological order. This includes observations from earlier seasons. The seller chooses `p_t` before observing `d_t`.

### Season clock

For every global period `t`, `SS_t` is one more than the number of complete blocks of `S` periods that ended before `t`. Thus season `i` occupies the `i`th consecutive block of `S` global periods.

### Within-season clock

For every global period `t`, `s_t` is its position in season `SS_t`. Count the periods of that season through `t`, starting at one. The count reaches `S` in the last period of each season.

### Inventory at season start

Whenever `s_t` is one, beginning inventory `c_t` is `C`. This applies to the first season and every subsequent season. Any unsold units from the preceding season have expired.

### Inventory within a season

Whenever `s_t` is later than the first selling period, determine `c_t` from the preceding beginning inventory `c_{t-1}`. Deduct one unit if `d_{t-1}` records a sale and retain the preceding inventory otherwise. With binary sales and the stockout rule, beginning inventory stays between zero and `C`, inclusively.

### Stockout

In any global period `t` with zero `c_t`, record zero for `d_t` and earn zero revenue. No demand draw is observed. The seller may still post any admissible `p_t`, and the posted price and recorded zero enter the history.

### One-period demand distribution

For every `\beta` in `B` and admissible `p`, demand `D(p)` at positive inventory is a Bernoulli variable. Its probability of one unit of demand is the value of `h` at the predictor formed from `\beta_0`, `\beta_1` and `p`. The probability of zero demand is the complement. The mean of `D(p)` is its one-unit probability.

### Demand at the posted price

For every global `t` and every reachable history with positive `c_t`, condition on all preceding prices and sale indicators and on the newly posted `p_t`. The indicator `d_t` follows the one-period Bernoulli law at `p_t`, using the true intercept `\beta_0^{(0)}` and true price coefficient `\beta_1^{(0)}` in `h`. Demand draws in distinct periods are independent conditional on selling prices. To obtain history probabilities under `\psi`, allocate each such history's probability to its sale and no-sale extensions in these proportions. At stockout the extension with a recorded zero receives the entire probability.

### Benchmark policy evaluation (1)

For each `\beta` in `B`, policy `\pi` in `\Pi`, positive inventory `c` through `C`, and selling period `s` from one through `S`, `V_\beta^\pi` is expected revenue from that state through the end of the season. Evaluate `h` at the predictor for the price prescribed by `\pi` in that state. With the resulting sale probability, the seller earns the entire prescribed price once and continues next period with one fewer unit. With the complementary probability, the seller earns zero and continues with the same inventory. Weight each branch's current revenue and continuation value by its probability and add the two contributions. The final selling period includes the pricing decision and has zero continuation value.

### Benchmark zero-inventory value (2)

For every `\beta` in `B`, every `\pi` in `\Pi` and every selling period `s` through `S`, `V_\beta^\pi` is zero at zero inventory. With no units to sell, the remaining periods of that season earn zero revenue at every admissible price.

### Benchmark terminal value

For every `\beta` in `B`, every `\pi` in `\Pi` and every inventory `c` from zero through `C`, set `V_\beta^\pi` to zero in the period immediately after `S`. This ends the single-season calculation for every possible amount of leftover stock.

### Optimal benchmark value

For each `\beta` in `B`, inventory `c` from zero through `C`, and period `s` from the first selling period through the terminal boundary, `V_\beta` takes the value of `V_\beta^\pi` under `\pi_\beta^*` at that state. The optimal value therefore inherits the zero-inventory and terminal boundary values.

### Marginal inventory value

For each `\beta` in `B`, each positive inventory `c` through `C`, and each period `s` from the first selling period through the terminal boundary, `\Delta V_\beta` measures the value of the last unit held. From `V_\beta` at inventory `c`, deduct the optimal value with one fewer unit in the same period. At the terminal boundary both inventory levels have zero value, so the marginal value there is zero.

### Zero-inventory marginal convention

For every `\beta` in `B` and every selling period `s` from one through `S`, assign zero to `\Delta V_\beta` at zero inventory. This specifies the marginal value at the lower inventory boundary.

### Benchmark optimal-value recursion (3)

For every fixed `\beta` in `B`, every positive inventory `c` through `C`, and every selling period `s` through `S`, compute `V_\beta` backward from the terminal boundary. Start with the next period's optimal value at the same inventory. For each candidate `p` in `[p_l,p_h]`, deduct from the price the next period's marginal inventory value `\Delta V_\beta` at `c`. Weight the resulting gain by the sale probability from `h` at that candidate price and parameter. Add the greatest such weighted gain to the starting continuation value. The deduction accounts for the value of the unit relinquished on a sale.

### Benchmark optimal action (3)

For every `\beta` in `B`, positive inventory `c` through `C`, and selling period `s` through `S`, `\pi_\beta^*` assigns the unique admissible `p` maximizing the gain in the preceding recursion. The gain uses the sale probability at `p` and the next period's `\Delta V_\beta` at the current inventory. At zero inventory, `\pi_\beta^*` may assign any price in `[p_l,p_h]` in every selling period.

### Lower-corner price assumption (4)

At the lower parameter corner `\beta_l`, evaluate `\pi_{\beta_l}^*` with full inventory `C` in the final selling period `S`. The resulting optimal price must be strictly above `p_l`. This tests the lower price bound using the specified single-season benchmark.

### Upper-corner price assumption (4)

At the upper parameter corner `\beta_u`, evaluate `\pi_{\beta_u}^*` with one unit in the first selling period. The resulting optimal price must be strictly below `p_h`. Together the two corner tests imply that for every `\beta` in `B`, every positive-inventory benchmark optimum lies strictly inside the price interval. The adaptive strategy may choose either endpoint.

### Regret definition (5)

For every admissible `\psi` and positive `T`, evaluate `\operatorname{Regret}` at the common true parameter `\beta^{(0)}`. Take `V_{\beta^{(0)}}` at full inventory `C` in the first selling period and count that value once for each of the `T` seasons. From this benchmark deduct the strategy's total expected revenue over those same seasons. Here `E` uses the prices `p_i` generated by `\psi` and the corresponding sale indicators `d_i` for every global period `i` in the objective. The benchmark is constant across strategies, so minimizing regret gives the same ordering as maximizing cumulative expected revenue.

## Reference policy and evaluation for the ten published instances

All ten registered instances use logit demand. The policy is selected by Bayesian dynamic programming over two public prices and a two-point design prior. It reads inventory and the history of its own prices and sales. Evaluation holds the true parameter fixed and propagates probabilities through every reachable sales history, across all seasons. Each result contains the expected-revenue enclosure under that parameter and an action table. The finite-menu Bayes optimum is reported separately. The earlier use of 40 simulated paths for some larger cases applies only to that earlier experiment.
