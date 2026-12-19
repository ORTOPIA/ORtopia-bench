# Full-horizon stochastic integer multicommodity resource-allocation policy model

## Scenario and formulation

A fleet operator assigns indivisible, reusable vehicles of different types to customer transportation requests that arrive over time. Different vehicle types can serve the same request, potentially earning different profits. Vehicles can also move empty to reposition. Travel can occupy multiple periods, so current assignments affect both future vehicle locations and future availability.

Demand is observed before each period’s decisions. The operator chooses a deterministic Markov policy for the entire demand horizon. Each decision depends on the period, the complete current resource state, and the current observed demand. Future demands are uncertain and are represented by a probability law.

The selected formulation combines customer-indexed demand with multiperiod travel. These resource balances and transitions replace the single-period versions. The complete stochastic policy model is retained. An exact finite-history representation is also specified below for independent finite-support period-demand vectors, positive integer travel times, and physically realizable initial inbound resources. These are restrictions on that representation’s input family, rather than universal restrictions on the abstract model.

Requests not served by the operator’s fleet are fulfilled externally by chartered vehicles. Loaded-movement profit measures the incremental benefit of in-house service relative to chartered service. Consequently, the model limits in-house service by demand without requiring the fleet to serve every request.

## Sets and indices

- `\mathcal{T}` is the set of demand and decision periods, starting at one and ending at `T`. The index `t` identifies a period.
- `\mathcal{I}` is the finite set of locations. The indices `i` and `j` identify origins and destinations. Every ordered location pair is included, including pairs with the same origin and destination. There is no separate admissible-arc set.
- `\mathcal{K}` is the finite set of vehicle types, indexed by `k`.
- `\mathcal{D}` is the finite set of customers or customer types, indexed by `d`.
- `t'` is an arrival-period index. Its differing specified scopes are explained under the resource transition and conditional state construction.
- `\mathcal{X}(R_t,D_t)` is the feasible movement-decision set for a current resource state and observed demand. It contains exactly the decisions satisfying Available-resource assignment, Customer demand limit, Empty-movement domain, and Loaded-movement domain.
- `\mathcal{Y}(R_t,D_t)` is the feasible decision-and-transition set. Each member consists of `x_t` and `R_{t+1}`; the movement decision belongs to `\mathcal{X}(R_t,D_t)`, and the pair satisfies Multiperiod resource transition.

The conditional finite-history representation additionally uses the following indices and collections:

- `L` is another name for `\tau_{\max}`. The arrival window `A_t` contains `L` consecutive integer arrival periods beginning at `t`. Windows are retained through the epoch immediately following the last decision period.
- `\mathcal{H}_t` contains every distinct positive-probability demand history observed through period `t`. The collection `\mathcal{H}_0` contains only the empty history. The symbols `h` and `g` identify histories.
- `\mathcal{P}_t` partitions `\mathcal{H}_t` according to equality of the entire current demand tensor.
- `\mathcal{Q}_t` contains every unordered pair of distinct histories within each partition of `\mathcal{P}_t`. These pairs are constructed without inspecting endogenous resource states.
- `a` indexes a complete current-state coordinate when used in the comparison auxiliaries. Such a coordinate identifies a location, a vehicle type, and an arrival period in the current window. The index `b` identifies a movement coordinate.
- `\mathcal{B}_0` records the derived prior-departure witness for the given initial resources. It is fixed data, not an additional prehorizon optimization problem.

## Parameters and fixed data

`T` is the positive integer number of demand and decision periods. The location, vehicle-type, and customer sets are finite and nonempty in the conditional input family.

`D_{ijt}^{d}` is the random number of requests from customer `d` requiring transportation from `i` to `j` during period `t`. The vector `D_t` collects these quantities over every origin, destination, and customer. A complete demand law is needed to define the expectation; one realized trajectory is insufficient. Temporal independence is stipulated in the original demand indexing, but no complete customer-resolved joint law or within-period customer independence is supplied by that statement.

For the conditional finite representation, demands are nonnegative integers, and complete period-demand vectors have finite support and are independent across periods. Dependence among entries within a period is allowed. The finite law contains all distinct positive-probability complete trajectories. Their probabilities are positive rational numbers that total one, and their joint law must factor into the period-vector marginals. This is the complete selected probability law, rather than sampled or truncated support. A symbolic demand-law description alone does not provide this finite representation.

`c_{ijt}^{ke}` is the deterministic cost coefficient for one type-`k` empty movement from `i` to `j` during period `t`. `c_{ijt}^{kdl}` is the deterministic incremental net-profit coefficient for one corresponding loaded movement serving customer `d`. These are finite real data. The general formulation imposes no universal sign restriction, distance formula, suitability restriction, or time-invariance rule on them.

`c_t^e` collects the empty-movement cost coefficients, and `c_t^l` collects the loaded-movement profit coefficients. The signed reward vector `c_t` places the negatives of the empty-cost entries first, followed by the loaded-profit entries. Their coordinate order matches the corresponding movement vectors. Empty coordinates are ordered by origin, destination, and vehicle type; loaded coordinates additionally use customer as the final index.

`\tau_{ij}` is the fixed travel duration from `i` to `j`. `\tau_{\max}` is the maximum duration over all ordered location pairs. Positive integer durations are required by the conditional finite construction; this is not asserted as a universal domain for the abstract formulation. Diagonal travel times must be supplied explicitly and do not automatically define instantaneous waiting.

The fixed equality indicator `\mathbf{1}_{\tau_{ij}}` returns one when the elapsed time between departure and arrival is exactly `\tau_{ij}`, and zero otherwise. It is a deterministic test, not an auxiliary binary decision or a tolerance-based comparison.

`R_1` is the given initial inbound-resource state. For the conditional construction, it explicitly specifies a nonnegative integer count for every location, vehicle type, and arrival period in `A_1`. Missing entries inside this window are not interpreted as zero.

`F_k` is the total number of type-`k` vehicles in `R_1`, obtained by adding their counts over all locations and initial arrival slots. It is derived from the initial state rather than independently chosen. The prefix probability `p(h)` is the total probability of all complete demand trajectories extending history `h`. The empty history has probability one; each conditional branch probability is its child’s prefix probability divided by its positive parent prefix probability.

## Decisions and resource states

`\pi` is the deterministic Markov policy being optimized. It consists of one decision function `X_t^{\pi}` for every period in `\mathcal{T}`. Each function accepts `R_t` and `D_t` and returns a feasible movement vector. The policy is function-valued; it is not a scalar integer policy identifier.

`x_{ijt}^{ke}` is the number of type-`k` vehicles sent empty from `i` to `j` during `t`. `x_{ijt}^{kdl}` is the number sent loaded along the same movement to serve customer `d`. The vectors `x_t^e` and `x_t^l` collect empty and loaded decisions, respectively. The vector `x_t` places the empty vector before the loaded vector. These vectors are aliases for the scalar movement decisions, not additional independent variables.

`R_{it't}^{k}` counts type-`k` vehicles inbound to location `i`, as recorded at epoch `t`, with arrival scheduled for `t'`. The component `R_{itt}^{k}` supplies vehicles available at `i` for the current decision. The vector `R_t` contains the complete current resource state. Only `R_1` is given; later states are generated by movements and transitions.

In the conditional finite representation, every nonempty history has a movement vector and a resulting next-state vector. Its current state is the state associated with its parent history. All demand children of the same parent share that current state. Subsequent state components are nonnegative integers, and each type-`k` component is bounded above by the derived fleet total `F_k`. Terminal next states are retained in `R_{T+1}`.

For every history pair in `\mathcal{Q}_t` and every current-state coordinate `a`, the auxiliary decisions `z_{hga}^{-}`, `z_{hga}^{0}`, and `z_{hga}^{+}` are binary. They identify whether the first history’s state coordinate is smaller, equal, or larger than the second’s. The binary `e_{hg}` identifies equality of the complete current states. These auxiliaries implement the deterministic Markov restriction without changing the operating decisions.

## Objective

Choose `\pi` to maximize expected total movement reward over all periods in `\mathcal{T}`, conditional on the given `R_1`.

For each period, origin, destination, and vehicle type, subtract the empty-movement count `x_{ijt}^{ke}` multiplied by its cost `c_{ijt}^{ke}`. For every customer as well, add the loaded-movement count `x_{ijt}^{kdl}` multiplied by its incremental net profit `c_{ijt}^{kdl}`. Each empty cost is counted once for its movement, independently of the number of customers. Equivalently, the matching entries of `c_t` and the policy’s output are multiplied and added to obtain the period reward.

For the complete finite law, weight each history’s period reward by `p(h)`, add over every history in `\mathcal{H}_t`, and then add over every decision period. This is the exact expectation for the selected law. There is no discount, terminal payoff, separate charter decision cost, or reward after the last demand period.

## Core constraint families

### Policy evaluation

For every `t` in `\mathcal{T}`, `x_t` must be exactly the output of `X_t^{\pi}` evaluated at `R_t` and the observed `D_t`. The function cannot use future demand or additional history as an argument. At a fixed period, identical current state and demand must produce identical movements.

This condition and feasibility apply at every state and demand outcome where the policy is used, rather than only along one fixed trajectory. The selected movement and resulting state must together belong to `\mathcal{Y}(R_t,D_t)`.

### Available-resource assignment

For every origin `i` in `\mathcal{I}`, vehicle type `k` in `\mathcal{K}`, and period `t` in `\mathcal{T}`, add `x_{ijt}^{ke}` over every destination `j`. Also add `x_{ijt}^{kdl}` over every destination and every customer `d` in `\mathcal{D}`. The resulting total must equal the currently available count `R_{itt}^{k}`.

Thus every available vehicle is assigned exactly once to an indexed empty or loaded movement. Vehicles scheduled to arrive later cannot be used now. There is no separate idle variable or relaxation allowing part of the available fleet to remain unassigned. Diagonal movements remain subject to their supplied travel times and coefficients.

### Customer demand limit

For every origin and destination in `\mathcal{I}`, customer `d` in `\mathcal{D}`, and period `t` in `\mathcal{T}`, add `x_{ijt}^{kdl}` over all vehicle types in `\mathcal{K}`. That total may not exceed `D_{ijt}^{d}`.

Vehicle types share each customer-specific demand limit. Service uses vehicles at the request’s origin. A positive gap between demand and in-house service is permitted because chartered service is handled outside this model.

### Empty-movement domain

For every origin, destination, vehicle type, and decision period, `x_{ijt}^{ke}` belongs to `\mathbb{Z}_{+}`, the nonnegative integers including zero. This restriction applies at every policy evaluation and prevents fractional vehicles. Its abstract declaration has no separate finite upper bound; resource assignment provides a state-dependent bound.

### Loaded-movement domain

For every origin, destination, vehicle type, customer, and decision period, `x_{ijt}^{kdl}` belongs to `\mathbb{Z}_{+}`. Customer indexing does not relax integrality. Resource availability and the customer demand limit bound the loaded counts at each policy evaluation.

### Multiperiod resource transition

For every destination `j` in `\mathcal{I}`, type `k` in `\mathcal{K}`, decision period `t` in `\mathcal{T}`, and arrival period `t'` later than `t`, construct `R_{jt',t+1}^{k}` from two contributions.

First, retain the previously scheduled inbound count `R_{jt't}^{k}` for that destination, type, and arrival period. Second, examine every origin `i` and add its current empty movements `x_{ijt}^{ke}` and its loaded movements `x_{ijt}^{kdl}` over all customers, but only when departure at `t` followed by duration `\tau_{ij}` arrives at `t'`. The equality indicator selects exactly these movements. Each new movement therefore enters its appropriate arrival slot, and existing future arrivals are preserved.

The specified arrival scopes differ: the component definition places `t'` in `\mathcal{T}`; the transition refers to every arrival later than `t`; and the state-vector definition uses arrivals beginning at `t` and ending strictly before the epoch reached by advancing `t` by `\tau_{\max}`, without truncating at `T`. These scopes are not silently identified. The following construction resolves transition accesses only for its stated conditional input family.

## Conditional exact finite-history construction

### INITIALIZATION VALIDATION

For every positive initial count at a destination, vehicle type, and arrival period in `A_1`, there must be an incoming origin whose `\tau_{ij}` is at least that arrival-period number. Subtracting that travel duration from the arrival period gives an integer departure epoch no later than zero, thereby explaining the count as vehicles already inbound before the first decision.

Choose the first qualifying origin in the supplied location order and record the destination, vehicle type, departure, arrival, and entire count in `\mathcal{B}_0`. Each record’s elapsed travel time must match its supplied travel duration. Aggregating the records by destination, vehicle type, and arrival must reproduce every initial-state entry. An initial positive count without a qualifying origin is inadmissible for this construction. No extra prehorizon capacity condition is introduced.

### BOUNDARY DERIVATION

Immediately before period `t`, a vehicle already inbound must have departed at an earlier integer epoch. Because its duration is at most `L`, its arrival is strictly earlier than the epoch reached by advancing `t` by `L` periods. Existing carry-in at that epoch or later is therefore zero.

Initialization supplies this property before the first decision. Current departures arrive during one of the next `L` periods. Retaining old future arrivals and adding current departures consequently produces precisely the next window. This argument applies inductively to all periods and depends on positive integer travel times and the stated initial realizability condition.

### COMPLETE STATE EVALUATOR

For each current epoch, store every location, vehicle-type, and arrival coordinate in `A_t`, ordered by location, vehicle type, and increasing arrival period. Read these stored counts for arrivals inside the window. For arrivals at least `L` periods beyond the current epoch, use the zero carry-in justified above. No transition requires a past-arrival access.

After every decision, construct all next-state coordinates for the next `L` arrival periods using Multiperiod resource transition. At the furthest arrival in this next window, the old carry-in is zero, but current movements of maximum duration can contribute. For later arrivals, both the movement contribution and carry-in vanish, so the transition has zero on both sides. Such entries are not additional free variables. Missing data within a stored window remain errors.

### FULL TREE CONSTRUCTION

Include every positive-probability demand prefix exactly once, including the empty prefix. Deduplicate only identical observed prefixes. Obtain each `p(h)` by adding the exact probabilities of all complete trajectories extending that prefix, and link each nonempty prefix to its immediate shorter prefix.

For each period and history, apply every core operating constraint to that history’s observed current demand, movement vector, current state, and next state. The current state before observing that period’s demand is shared by all children of the same parent. Each child has its own movements and resulting next state. The first-period children all use `R_1`.

Do not sample or prune histories, merge distinct histories according to states, fix actions to a feasibility witness, or replace this tree by separate remaining-horizon problems. Shared prefix decisions ensure that choices cannot anticipate observations beyond the current period. The next family additionally enforces the Markov restriction.

### MARKOV CONSISTENCY

For every period `t`, every pair of histories `h` and `g` in `\mathcal{Q}_t`, and every full current-state coordinate `a`, impose the following exact comparison rules:

1. `z_{hga}^{-}`, `z_{hga}^{0}`, and `z_{hga}^{+}` are binary, and exactly one is selected.
2. Selecting `z_{hga}^{-}` requires the first history’s coordinate to be at least one vehicle smaller than the second’s. Selecting `z_{hga}^{0}` requires the coordinates to be equal. Selecting `z_{hga}^{+}` requires the first coordinate to be at least one vehicle larger than the second’s. Integer states make these cases exhaustive and mutually exclusive.
3. `e_{hg}` is one if and only if every coordinate’s `z_{hga}^{0}` is one. It is the logical AND over the complete current resource state, enforced in both directions.
4. When `e_{hg}` is one, every movement coordinate `b` must agree between the two histories, including all empty movements and all customer-indexed loaded movements.

The pair set already guarantees equality of current demand. Thus these rules impose identical actions whenever both Markov arguments agree. Unequal states need not yield unequal actions. The representation uses exact indicator and AND constraints, or a separately justified exact equivalent; an arbitrary large constant is not part of the formulation.

### FLEET CONSERVATION AND OBJECTIVE BOUND

For each vehicle type `k` at every stored epoch, adding all state counts over locations and the entire current arrival window gives `F_k`. Old future arrivals are retained, while every currently available vehicle is replaced by exactly one movement entering exactly one next-state arrival slot. Consequently, each type-`k` movement and state coordinate lies between zero and `F_k`. These are derived bounds, not independently selected fleet restrictions.

Let `F` denote the total of `F_k` over all vehicle types, and let `C_t` denote the largest absolute movement coefficient in period `t`. The absolute total reward of any demand path is bounded by `F` multiplied by the total of `C_t` over the horizon. Hence the expected reward is finite for the conditional family. This is an analytical bound, not a reported objective value.

### TERMINAL BOOKKEEPING

Perform the resource transition after the final decision and retain `R_{T+1}` over `A_{T+1}`. Arrivals after `T` are valid, and movements are not prohibited because they finish after the demand horizon. There are no subsequent decisions or reward periods, and no salvage value is added.

### FINITE-FORMULATION EXACTNESS

Evaluating any feasible deterministic Markov policy on every demand history produces tree decisions satisfying the operating constraints and Markov-consistency rules. Conversely, those rules give a unique action at every encountered combination of period, complete state, and current demand. Starting from `R_1`, the same transitions reproduce all tree states and actions. The probability-weighted objective therefore agrees with the policy objective wherever the policy is used. This equivalence is conditional on the stated demand and state-construction assumptions.

## Linked exact value functions

### LINKED VALUE FUNCTIONS

The plain symbol `V_t` has two roles, distinguished by its arguments. With arguments `R_t` and `D_t`, it is the maximum achievable current reward plus the continuation value `V_{t+1}` evaluated at `R_{t+1}`, choosing over every pair in `\mathcal{Y}(R_t,D_t)`. The current reward uses the same `c_t` and `x_t` as the policy objective.

With only `R_t` as its argument, `V_t` is the conditional expectation, given that state, of the demand-conditioned value just described. Combining these two definitions gives the exact expected maximization recursion at each decision period. These functions are linked optimal values, not independently selectable continuation coefficients.

No terminal-value equation for `V_{T+1}` is specified. The linked recursion is therefore presented without an invented terminal condition. The finite-history objective directly represents the full-horizon reward and adds no terminal payoff. Monte Carlo approximations, approximate value functions, posterior deterministic programs, and updating algorithms are outside this formulation.
