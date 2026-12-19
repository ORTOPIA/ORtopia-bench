# One-warehouse multistore inventory control with censored demand

## Setting

A fast-fashion retailer begins a selling season with a fixed quantity of a product in one central warehouse. Each period, it decides how much to send to each store and how much to retain for later periods. The warehouse receives no further replenishment. Stock is nonperishable, and shipments go directly from the warehouse to stores and arrive immediately. When a store sells out, the retailer observes how many units it sold, while any demand beyond those sales remains unobserved. Formulation (P) describes this allocation problem as a finite-horizon stochastic control problem under bounded continuous demand.

## Sets and indices

- `[N]` is the set of stores, numbered consecutively from one through `N`. The index `i` identifies a store, and `N` is a positive integer.
- `[T]` is the set of decision periods, numbered consecutively from one through `T`. The index `t` identifies a period, and `T` is a positive integer. The inventory update in the last period determines store stock at the terminal boundary.

## Parameters

- `W` is the fixed opening warehouse stock, a finite nonnegative quantity. For each store `i` in `[N]`, `I_{i,1}^{\pi}` is its observed opening stock, held separately from `W`. Each policy starts with the same store observations. A numerical instance supplies finite nonnegative values for them. The model leaves their values and initialization law unspecified.
- For each store `i` in `[N]`, `h_i` is the strictly positive holding cost per unit left after a period's demand, `b_i` is the strictly positive lost-sales cost per unit of unfilled demand, and `c_i` is the nonnegative shipment cost per unit delivered. All three rates are finite.
- `w` is the finite signed cost per unit left in the warehouse after period `T`. A positive value charges for disposal, a negative value credits the residual stock, and zero gives no terminal charge. For each store `i`, obtain the adjusted unit shipment cost `c'_i` by subtracting `w` from `c_i`. The adjusted rate can have either sign or be zero.

### Demand law and known bounds

For every store `i` in `[N]` and period `t` in `[T]`, `D_{i,t}` is the exogenous demand realized after the shipment decision. Demands at a given store are independent over time and have the same continuous distribution function `F_i` and density `f_i` in every period. Demands are also independent across stores, whose distributions may differ. These marginals and independence assumptions determine the joint law of the entire demand history.

The four common bounds are known. Demand lies almost surely in the closed interval from `\underline{D}` to `\overline{D}`. The lower endpoint is strictly positive, and the upper endpoint is finite and strictly larger. At every point of that interval, each `f_i` is at least `\underline{f}` and at most `\overline{f}`. The lower density bound is strictly positive and the upper bound is finite. Each density has total area one on the interval. At any point in the interval, `F_i` is the accumulated area under `f_i` from the lower endpoint to that point. Its value is zero below the support and one above it.

The earlier numerical input family represented an admissible `f_i` by heights at two or more strictly increasing knots spanning both demand endpoints. Each height satisfies the density bounds. Linear interpolation gives the density between knots, and the areas of the resulting trapezoids must total one. Accumulating these areas, including the partial trapezoid up to an interior evaluation point, gives `F_i` exactly. The general demand assumption also admits other densities satisfying the stated bounds and normalization.

## Decision variables, states and observations

The decision variable `\pi` is a sequence of nonanticipating rules, one for each `t` in `[T]`. At the start of a period, the retailer observes opening stock `I_{i,t}^{\pi}` at every store `i` in `[N]` and the warehouse stock remaining after all earlier shipments. Using these observations, past decisions and past observed sales, the rule chooses one real-valued shipment quantity for each store. The decision must be measurable with respect to this pre-demand information. Identical observed histories receive identical decisions. The rules may depend on the entire observed history and need not be continuous. Continuously varying sales histories make the general multistage policy problem infinite-dimensional.

At each store, `y_{i,t}^{\pi}` is the order-up-to level chosen by `\pi`, namely the stock available immediately after delivery and before demand. The shipment quantity is the increase from `I_{i,t}^{\pi}` to `y_{i,t}^{\pi}`. After `D_{i,t}` realizes, observed sales are the smaller of `y_{i,t}^{\pi}` and `D_{i,t}`. Unfilled demand is lost in that period. The opening stocks of subsequent periods are states determined by deliveries and sales. A learning policy knows the four bounds and receives censored sales feedback. The benchmark policy also knows the true demand laws and makes each shipment decision before observing that period's demand.

## Objective and policy evaluation

`V^*` is the minimum total expected cost over feasible policies `\pi` that know the true demand laws. For every `i` in `[N]` and `t` in `[T]`, compare `D_{i,t}` with `y_{i,t}^{\pi}`. Charge `b_i` for each unit by which demand exceeds available stock, and `h_i` for each unit by which available stock exceeds demand. When stock exactly meets demand, both charges are zero. Holding cost applies in the last period as well. Take the expectation of these charges and add `c'_i` per expected unit shipped, using the increase from `I_{i,t}^{\pi}` to `y_{i,t}^{\pi}` to measure the shipment. Sum these costs over all stores and periods. Expectation `\mathbb{E}` uses the full joint demand law, including the dependence of later decisions and stocks on earlier sales.

Add one fixed amount to this total by applying `w` to every unit of `W`. Each shipped unit removes its terminal warehouse charge through the adjustment in `c'_i`. This accounts for the physical shipment cost on every unit delivered and the signed terminal charge on every unit left in the warehouse. For any feasible `\pi`, `V^{\pi}` is this same expected cost evaluated at that policy. The expected regret function `\mathcal{R}` assigns to the policy the amount obtained by subtracting `V^*` from `V^{\pi}`.

## Constraints

All three families must hold jointly with probability one under the full joint demand law and the observation histories induced by `\pi`.

### Cumulative warehouse stock budget

For each `t` in `[T]` and `i` in `[N]`, count the units delivered as the increase from `I_{i,t}^{\pi}` to `y_{i,t}^{\pi}`. The realized total across all stores and all periods must be at most `W`. This is one shared budget for the entire horizon. Together with nonnegative shipments, it limits each period's combined deliveries to the warehouse stock remaining after earlier periods.

### Store inventory carryover

For every `i` in `[N]` and `t` in `[T]`, the next opening stock `I_{i,t+1}^{\pi}` must equal the units left unsold from `y_{i,t}^{\pi}`. If `D_{i,t}` is below that level, deduct the realized demand from the level and carry the balance forward. If demand reaches or exceeds the level, carry forward zero. Starting from `I_{i,1}^{\pi}`, this rule determines every subsequent store stock, including the terminal stock after period `T`.

### Nonnegative shipments

For every `i` in `[N]` and `t` in `[T]`, `y_{i,t}^{\pi}` must be at least `I_{i,t}^{\pi}`. Choosing the opening level sends zero units. Any higher level requires a delivery from the warehouse. Existing store stock therefore cannot be withdrawn for return to the warehouse or transfer to another store.

## Regret benchmark and the earlier DBS experiment

With public costs, opening stocks and bounds fixed, the store laws remain unknown to the learner. The same policy must choose the same shipments whenever past actions, stocks and censored sales agree. Compare its expected cost with the smallest cost attainable by knowing the demand laws before choosing a policy, under the same shipment timing and inventory restrictions. For the probe rule, count probe periods in which a store sells its entire target. Add one to this count and divide by the number of probe periods plus two. Multiply by the sum of that store’s shortage and holding costs, then subtract its holding and adjusted shipment costs. After probing, the prescribed number of highest-ranked stores receive high targets and the others receive low targets. Break ties by ascending store index. Report the expected cost and regret enclosure for each registered law, plus a finite regret ceiling valid across all allowed laws for each public design. State separately what the DBS simulation establishes and which optimality or worst-case values remain open.

Run the store-level and inventory-price searches using censored sales. Stop ordering when the warehouse empties and continue accounting for the remaining store inventory. Report the experimental and theorem-tuned executions separately.

The dual price is the nonnegative maximizer of the paper's relaxation with end-of-horizon sell-back. Write \(c_i'=c_i-w,\ a_i=b_i-c_i'\), and \(g_i=h_i+a_i\). Assumption 2 requires \(0\le\lambda^*\le\min_i a_i\). In the earlier DBS experiment, the ten inputs have a common \(a_i\), so the source bound \(\lambda^*\le\max_i a_i\) certifies the requirement. Under Assumption 1, a positive demand density on the known support makes the preselected target's tie event have probability zero; the controller can count sales strictly below the target.

Let \(E=\lceil\log_2(T\overline D)\rceil\). For the distribution-uniform DBS guarantee in Theorem 1 (PDF p. 10), the common positive parameters must satisfy
$$
\begin{aligned}
1<\beta&\le4, & C_0&\ge\max\{4/\beta^2,2E\},\\
C_1&\ge\sqrt{3/2}\,g_i\sqrt{\log T} &&\text{for each store }i,\\
C_2&\ge(\overline D+C_1/(h_i\underline f))\sqrt{2\log(NT)E} &&\text{for each store }i,\\
C_3&\ge\max\left\{\sqrt{C_0}\min_i a_i,\;2C_2\big/\min_i\frac{h_i^2}{g_i^3\overline f}\right\}.
\end{aligned}
$$
The earlier theorem-tuned DBS runs used \(\beta=4,\ C_0=2E\) and independently verify all four inequalities. For each registered demand law report the resulting expected cost and its regret interval. The paper's \(\widetilde O(N\sqrt T)\) rate is an asymptotic guarantee.

## Reference policy and evaluation for the ten published instances

Each of the ten cases has two periods and 4–15 stores. Stores open empty. At the beginning of each period the policy ships the opening warehouse stock divided by twice the store count to every store. It exhausts the warehouse exactly over two periods and uses no unobserved demand. The two evaluation environments alternate the store demand types in opposite orders. Each type assigns probability mass to demand intervals and uses a uniform density within each interval. Integration gives one exact expected cost per environment and a separate bound on regret against the oracle for that environment. The earlier probing and DBS experiments in the LaTeX source have their own horizon, demand encoding and tuning. The published two-period costs evaluate the equal-shipment policy.
