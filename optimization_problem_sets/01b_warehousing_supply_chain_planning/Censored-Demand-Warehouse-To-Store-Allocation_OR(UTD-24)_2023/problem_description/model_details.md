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

A piecewise linear representation specifies an admissible `f_i` by heights at two or more strictly increasing knots spanning both demand endpoints. Each height satisfies the density bounds. Linear interpolation gives the density between knots, and the areas of the resulting trapezoids must total one. Accumulating these areas, including the partial trapezoid up to an interior evaluation point, gives `F_i` exactly. The general demand assumption also admits other densities satisfying the stated bounds and normalization.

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

## Decisions and evaluation by instance

The small, medium and large instances use a two-period design with public priors on independent store types. The stockout-based policy uses integer shipments. Choose the initial allocation before observing demand. The second allocation can depend on the joint stockout history. Each allocation must respect the remaining warehouse stock. Minimize expected total cost under the instance distribution.

The initial stock in each store is zero. Each store draws its type once, independently, with type-1 probability `prior_probability_type1`. Conditional on this type the two demands are independent. The first label in `demand_labels` has probability `low_mass_by_type`. Distribute the remaining mass among the subsequent labels according to the same type’s row of `high_weights`.

Choose any nonnegative integer first shipment vector within the stock limit. The entries in `first_delivery_menu` are examples. For the next shipment give one row for every binary string in store order. A bit is 1 if sales equal the first shipment, including zero shipments. Keep unsold inventory. Each period charge shipping on new deliveries, holding on surplus and shortage on unmet demand. Add disposal on final warehouse stock. Average over both demands and the persistent types. The continuous profiles are auxiliary data. A fixed two-row schedule is evaluated by the same expectation.

In the empirical instance choose the fraction of stock distributed equally to the four stores on day one and a positive integer weight for stores that sell out. Allocate the remaining stock on day two in proportion to these weights, using weight one for the other stores.
