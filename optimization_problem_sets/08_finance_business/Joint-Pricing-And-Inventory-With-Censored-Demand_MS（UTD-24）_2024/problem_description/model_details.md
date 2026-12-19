# Joint pricing and inventory control with censored demand

## Scenario and background

In `P_4`, a firm sells one product over a finite horizon. At the start of each period, it observes its inventory, posts a price, and orders enough units to reach a chosen stock level. The order arrives immediately, and the per-unit purchasing cost is zero. The price affects demand, and the stock level determines both how much demand the firm can fill and what it can learn from sales. When the product sells out, any excess demand is lost and its size is unobserved.

## Sets and indices

- **Decision periods.** `t` indexes consecutive periods from one through `T`, inclusive. The final inventory update produces `x_{T+1}`.
- **Feasible prices.** A generic price `p` ranges over the closed real interval with lower endpoint `\underline p` and upper endpoint `\bar p`. Every price in this interval is available in every period.
- **Attainable mean demand rates.** A mean demand rate `d` ranges over the closed real interval with endpoints `\underline d` and `\bar d`. This is the image of the feasible price interval under `\lambda(\cdot)`.
- **Shock support.** `\operatorname{supp}(\mu)` is a compact subset of the real line. At each price, shifting this set by the mean demand at that price gives the support of realized demand.
- **Observed decision and sales history.** `s` indexes periods strictly before `t`. The history records, in time order, the posted price `p_s`, the order-up-to level `y_s`, and observed sales `o_s` for each such period. The history is empty at the first decision. Current inventory `x_t` is observed separately.

## Parameters

- `T` is a finite positive integer. `x_1` is the observed, finite initial stock supplied for the policy evaluation.
- `\underline p` and `\bar p` are finite, nonnegative price endpoints, with the lower endpoint strictly smaller than the upper endpoint. The same ordering and finiteness conditions hold for the nonnegative mean demand endpoints `\underline d` and `\bar d`.
- `\lambda(\cdot)` is the deterministic mean demand curve, unknown to the firm. It is a strictly decreasing bijection from feasible prices onto attainable mean demand rates. The highest price gives `\underline d`, and the lowest price gives `\bar d`. The inverse `\lambda^{-1}` gives the price associated with each mean rate. The curve is twice continuously differentiable in the interior of the price interval. There, the absolute values of its first and second derivatives are each bounded above by the finite constant `\Lambda`.
- `b` is the finite penalty per unit of unmet demand. `h` is the finite holding cost per unit left at the end of a period, including the final period.
- `\mu` is the demand shock law, unknown to the firm. Its density is `f_{\mu}` and its cumulative distribution function is `F_{\mu}`. The period shocks `\varepsilon_t` are independent draws from this same law. Each has mean zero, also conditional on the chosen price. `\varepsilon` denotes one draw when evaluating a single period.
- `\phi(p)` is the critical fractile at price `p`. Its numerator is the lost-sales penalty `b` plus the price `p`. Its denominator is that same amount plus the holding cost `h`. At every feasible price the denominator must be nonzero and the resulting probability must be attained by `F_{\mu}`. The density bounds apply at every shock value `u` whose cumulative probability lies between the critical fractiles at `\underline p` and `\bar p`, inclusive. Throughout that band, `f_{\mu}` is at least `\kappa` and at most `K`, and the absolute value of its derivative is at most `K`. Both constants are known and finite. `\kappa` is positive and at most one, and `K` is at least one.
- `\bar y` is a known finite upper bound for the joint full-information benchmark stock level `y^*`. Admissible inputs have a joint benchmark price `p^*` strictly between the price endpoints and a corresponding `y^*` strictly between zero and `\bar y`.

## Decision Variables

- `p_t` is the continuous posted price chosen before demand in period `t` for the observed inventory and history.
- `y_t` is the continuous order-up-to level chosen at that same decision. It specifies the stock available immediately after replenishment. Its lower bound is `x_t`, and it has no finite upper bound.

The firm chooses a policy specifying both actions at every admissible observed inventory and history in every period. With a fixed `x_1`, there is one initial decision. With two or more periods, later sales histories can range over a continuum, so the optimization over policy functions is infinite-dimensional. Demand `D_t`, observed sales `o_t`, next inventory `x_{t+1}`, and realized profit `q_t` are determined by the actions and shocks.

## Objective

Maximize expected cumulative profit from the supplied `x_1`. For every period `t` from one through `T`, take the expectation of the full realized profit `q_t` and add these expectations across periods. The expectation uses independent shocks from `\mu` over the entire horizon. It therefore accounts for the random inventories and sales histories that determine later choices of `p_t` and `y_t`.

## Constraints

### Pre-demand information

In every period `t`, the choices of `p_t` and `y_t` must be measurable functions of `x_t` and the past observations `p_s`, `y_s`, and `o_s`. Histories giving the firm identical information must receive identical decisions. The firm chooses before `\varepsilon_t` is realized. The true `\lambda(\cdot)`, the true `\mu`, latent shocks, and past unobserved shortages are unavailable as decision inputs.

### Price feasibility

In every period `t` and at every decision history, `p_t` must be at least `\underline p` and at most `\bar p`. Either endpoint may be posted.

### Nonnegative replenishment

In every period `t` and at every decision history, `y_t` must be at least `x_t`. The firm orders the amount by which `y_t` exceeds `x_t`. Choosing the current stock level gives an order of zero.

### Demand realization

In every period `t`, for each shock realization, evaluate `\lambda(\cdot)` at `p_t` and add `\varepsilon_t` to obtain `D_t`. A negative result is retained as realized demand in all subsequent period calculations.

### Censored sales

In every period `t` and for every realization, `o_t` is the smaller of `D_t` and `y_t`. Sales below `y_t` reveal `D_t` exactly. Sales equal to `y_t` reveal only that demand reached or exceeded the available stock.

### Inventory transition

Starting from `x_1`, determine `x_{t+1}` in each period `t` for every realization. Subtract `D_t` from `y_t` and carry forward the larger of the result and zero. The firm can compute the same inventory by subtracting observed sales `o_t` from `y_t`. The rule also determines terminal inventory `x_{T+1}`.

### Realized profit

For every period `t` and every realization, calculate `q_t` by valuing each unit of `o_t` at `p_t`, deducting `b` for each unit by which `D_t` exceeds `y_t`, and deducting `h` for each unit by which `y_t` exceeds `D_t`. Each deduction is zero when its corresponding excess is absent. Equivalently, one can value all of `D_t` at `p_t`, then deduct both `p_t` and `b` for each unmet unit and `h` for each leftover unit. The firm observes sales revenue and can deduct the holding cost using observed leftover stock. The censored shortage makes full `q_t` generally unobservable. Neither unbiased reward feedback nor unbiased full-gradient feedback is available.

## Full-information benchmark and regret

For a fixed price `p` and stock level `y`, `Q(p,y)` is the expected one-period profit obtained by applying the realized-profit rule and averaging over `\varepsilon` drawn from `\mu`. Averaging this value at the policy's actions over the histories in period `t` gives the expected `q_t` used in the objective. The untruncated expected revenue `r(p)` values every unit of mean demand `d` at the corresponding price `p`.

At a fixed feasible `p`, expected profit is concave and continuously differentiable in stock. The maximizing level `y^*(p)` is the mean demand at `p` plus the shock quantile `z_p` whose cumulative probability under `F_{\mu}` is `\phi(p)`. The resulting expected profit is `G(p)`. Maximizing `G(p)` over feasible prices gives a joint benchmark price `p^*`, and the associated stock level is `y^*`. Using that same pair in every period requires `y^*` to cover the starting inventory at every decision, including `x_1`. Cumulative `\operatorname{regret}` is the expectation of the total gap over all `T` periods, obtained in each period by subtracting the expected one-period profit at the policy's chosen actions from the expected one-period profit at the joint benchmark.

## Reference policy and evaluation for the ten published instances

Each registered case starts with no inventory and specifies two fixed demand environments. The same policy in both environments posts the price two-thirds of the way from the lower to the upper allowed price and replenishes to four units before demand. Excess demand is unobserved. In the continuous model, the shock before centering has a linear density on [0,3] with a slope determined by the environment. Exact integration gives a separate finite-horizon profit and regret interval in each environment. The finite approximation also uses a two-point demand law. The earlier 200-path learning experiment used a different noise density.
