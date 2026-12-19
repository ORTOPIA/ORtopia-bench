# Infinite-horizon stochastic direct-delivery DIRP

## Scenario and daily sequence

A green hydrogen supplier serves geographically dispersed customers by vehicle. Wind and solar generation make daily hydrogen supply uncertain, and customer demand is also uncertain. The supplier must decide how much stock to retain, sell externally, or deliver to each customer. A delivery can prevent lost sales at one customer while leaving less stock for other customers or future days.

Each day begins with an observation of inventory at every location. The supplier then chooses external sales, direct deliveries, and vehicle assignments. Only after these decisions take effect do the day's supply and customer demands become known. All possible outcomes for that day share the same decision at the observed state. End-of-day inventories become the next day's starting inventories.

## Sets, indices, and states

- `N` is the positive integer number of customers. The customer set `\mathcal{N}` contains the indices from one through `N`. The location set `\mathcal{N}^{0}` also includes location zero, the supplier. `i` indexes a location or a customer, according to the set specified.
- `\mathcal{T}` contains every integer day starting at zero. `t` indexes a decision day. `T` is a positive integer counting the days included in an average.
- `x` is the pre-decision inventory state. Its coordinate `x_i` is the starting stock at location `i`, and `x_0` is the supplier's starting stock. The state space `\mathcal{X}` contains every combination in which each coordinate is a real quantity from zero through its location capacity `U_i`, inclusive. A state-conditioned evaluation may start at any specified `x` in `\mathcal{X}`.
- `A(x)` is the set of daily quantity choices at state `x` for which an accompanying vehicle assignment satisfies constraints (1) through (6). `A_t(x)` denotes this same feasible set on day `t`.
- `s` is the inventory state immediately after sales and deliveries and before the random outcome. `x'` is the next day's pre-decision state after that outcome.

## Parameters and uncertainty

- `U_i` is the finite, nonnegative storage capacity of each location `i` in `\mathcal{N}^{0}`. Customer storage must accommodate a delivery before demand occurs. Supplier capacity `U_0` limits how much stock the supplier can retain after new supply arrives.
- `q` is the nonnegative integer number of homogeneous vehicles available each day. `C` is the finite, nonnegative carrying capacity of each vehicle. Each vehicle can make at most one direct round trip per day. Several vehicles may serve the same customer.
- For each customer `i` in `\mathcal{N}`, `d_i` is the finite, nonnegative one-way distance from the supplier. `W` is the fixed cost per vehicle dispatched, and `w` is its travel cost per unit of distance.
- `\rho` is the profit per unit sold externally, whether the supplier chooses the sale in the morning or must sell excess stock at the end of the day. `h_s` and `h_c` are daily holding costs per unit retained at the supplier and at a customer, respectively. `\ell` is the penalty per unit of unmet customer demand. All monetary rates are finite.
- `O` collects the exogenous quantities. `O_0` is incoming supply at the supplier, and `O_i` is demand at customer `i` in `\mathcal{N}`. For any location `i` in `\mathcal{N}^{0}`, `\Phi_i` is the discrete support of its nonnegative quantity, and `\phi_i` is one supported realization. `\Phi` is the collection of these marginal supports. `\phi` collects the realized quantities for all locations.
- The marginal laws are known and stationary. At each location, `\mathbb{P}` assigns a positive mass to each supported value `\phi_i` of `O_i`, and the masses total one. A finite support can be specified by listing every value with its mass. A countably infinite support requires its complete law.
- `O_t` is the random vector on day `t`, and `\phi_t` is its joint realization. The daily joint support `\Phi_t` contains every tuple formed by choosing one value from each location's `\Phi_i`. Draws are independent across locations and days. The joint mass under `\mathbb{P}` for a tuple is obtained by multiplying the marginal masses of its selected values across all locations.

## Decision variables

At every day `t` in `\mathcal{T}` and observed state `x` in `\mathcal{X}`, the supplier chooses the following quantities and assignments together.

- `a_0` is the continuous quantity of starting supplier stock sold externally. It ranges from zero through `x_0`, subject to the shared stock budget.
- `a_i` is the continuous quantity delivered directly to customer `i` in `\mathcal{N}`. It is nonnegative and separately limited by the supplier's starting stock, the customer's unused storage space, and the carrying capacity of the assigned vehicles.
- `b_i` is the nonnegative integer number of vehicles dispatched to customer `i` in `\mathcal{N}`. It can range from zero through `q`, subject to the fleet budget shared by all customers.

`a` denotes the quantity tuple consisting of the external sale followed by the customer deliveries. `a_t` denotes that tuple on day `t`. The accompanying vehicle counts determine the dispatch cost of the chosen decision.

## Objective (9)

`Z^*` is the minimum expected long-run average monetary cost per day over feasible state-dependent policies. For a given starting state, a policy chooses `a_t` from `A_t(x)` and an accompanying vehicle assignment on each day `t` in `\mathcal{T}`. Accumulate the action cost `c_x(a_t)` and realization cost `c_s(\phi_t)` for the first `T` days, starting at day zero. Take the expectation `\mathbb{E}` over the supply and demand histories and their resulting inventory states, then divide by the number of days `T`. The policy criterion is the ordinary limit of this expected daily average as `T` grows without bound. All days carry equal weight.

## Constraints, costs, and state transitions

Each rule applies on every day `t` in `\mathcal{T}` at each observed state `x` in `\mathcal{X}`. The outcome-dependent rules apply to every joint realization in `\Phi_t` after the day's decision.

### Supplier stock budget (1)

Across all locations in `\mathcal{N}^{0}`, the total quantity withdrawn through the external sale `a_0` and deliveries `a_i` to customers in `\mathcal{N}` can be at most `x_0`. Only stock already present at the supplier can fund these withdrawals.

### Customer receiving capacity (2)

For each customer `i` in `\mathcal{N}`, the starting inventory `x_i` together with the delivery `a_i` must fit within `U_i`. Space that demand may free later in the day is unavailable when the delivery arrives.

### Vehicle load capacity (3)

For each customer `i` in `\mathcal{N}`, delivery `a_i` can be at most the combined carrying capacity of its `b_i` assigned vehicles, each with capacity `C`. Partial loads are feasible. With zero assigned vehicles or zero vehicle capacity, the delivery quantity must be zero.

### Daily fleet availability (4)

Total the vehicle counts `b_i` over all customers `i` in `\mathcal{N}`. This total can be at most `q`. Each assigned vehicle uses one of the fleet's available trips for that day.

### Quantity domain (5)

For every location `i` in `\mathcal{N}^{0}`, `a_i` is a nonnegative real quantity. This permits zero and fractional quantities for both the supplier's external sale and every customer delivery.

### Vehicle assignment domain (6)

For every customer `i` in `\mathcal{N}`, `b_i` must be a nonnegative integer. An assignment therefore counts whole vehicles, including the possibility of dispatching none.

### Transportation cost definition

For each customer `i` in `\mathcal{N}`, charge each dispatched vehicle `W` once and apply `w` to the distance traveled on both the outward and return legs, each of length `d_i`. Charging this amount for each of the `b_i` vehicles gives the customer's transportation cost `c_i^{T}(b_i)`.

### Action cost definition (7)

For the decision at `x`, total `c_i^{T}(b_i)` over all customers in `\mathcal{N}` using the vehicle counts chosen with `a`. Deduct profit at rate `\rho` for every unit of the discretionary external sale `a_0`. The result is the immediate action cost `c_x(a)`.

### Post-decision supplier inventory

Start with `x_0` and withdraw all quantities `a_i` indexed by `\mathcal{N}^{0}`, including the external sale and every customer delivery. The remainder `s_0` is the supplier coordinate of `s` before incoming supply arrives.

### Post-decision customer inventory

For each customer `i` in `\mathcal{N}`, add delivery `a_i` to starting inventory `x_i`. The resulting coordinate `s_i` of `s` is the stock available to meet that day's demand.

### Realization cost definition (8)

For each post-decision state `s` and joint outcome `\phi` in `\Phi_t`, combine the arriving supply `\phi_0` with `s_0`. The supplier must sell every unit above `U_0` and retains the rest. Deduct `\rho` for each unit of overflow sold and charge `h_s` for each unit retained.

For every customer `i` in `\mathcal{N}`, use `s_i` to fill realized demand `\phi_i` as far as stock allows. Charge `h_c` for each unit left over and `\ell` for each unit of demand left unfilled. When demand exactly exhausts stock, both customer charges are zero. The supplier's net cost and all customer charges together give `c_s(\phi)`.

### Supplier transition

For each `s` and joint outcome `\phi` in `\Phi_t`, the next supplier inventory `x'_0` is the smaller of `U_0` and the stock available after adding `\phi_0` to `s_0`. This carries the inventory retained after the compulsory sale into the next day.

### Customer transition

For each customer `i` in `\mathcal{N}` and each joint outcome `\phi` in `\Phi_t` at `s`, the next inventory `x'_i` is the stock left after meeting demand `\phi_i` from `s_i`. It is zero whenever demand reaches or exceeds available stock. Unfilled demand is lost. These customer inventories and `x'_0` form `x'`, which the supplier observes as `x` the following day.

## Associated cumulative-cost recursion (10)

`V_t(x)` is the expected cumulative future cost under the optimal policy starting on day `t` at state `x`. For each candidate `a_t` in `A_t(x)` and its accompanying assignment, start with `c_x(a_t)`. For every `\phi_t` in `\Phi_t`, combine `c_s(\phi_t)` with the value function evaluated on the following day at the resulting `x'`. Weight each combined amount by the joint mass that `\mathbb{P}` assigns to this realization of `O_t`. Add all weighted amounts to the action cost and take the minimum across feasible decisions.

The recursion accumulates undiscounted costs without an average-cost adjustment. Finiteness of its cumulative value and equivalence to objective (9) would require separate justification. The formulation also leaves open whether the ordinary average limit exists for every feasible policy and whether all starting states yield the same optimal average.

## The ten published instances

The ten instances supply the daily fleet size, vehicle capacity, initial supplier stock, supplier capacity and discrete supply law in the JSON. The named NPZ contains the station columns, including the travel-distance numerators and the station-specific data used to construct discrete demand. Use these input data for each direct, round-trip delivery. Evaluate a feasible inventory, dispatch and outside-sales policy by its expected long-run average cost per day under (9). The separate initial-day sparse program has a surrogate objective.

The reference groups the stations into three daily rotation phases. It limits deliveries by available stock, fleet and receiving space, then sells the remaining supplier stock. The three-day inventory transition and Poisson equations give its exact rational average cost, an upper bound on the optimum. A long-run flow relaxation gives a separate rational lower bound.
