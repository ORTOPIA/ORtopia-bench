# Per-time-step MDPP dispatching for shared automated electric vehicles

## Scenario and scope

An operator dispatches shared automated electric vehicles to waiting customers. Each customer-charge node represents a geographic zone and a particular charge level, so several customer nodes can correspond to the same zone. At each decision epoch, the operator observes the waiting time of the head-of-line customer at every node and receives estimated vehicle-to-customer dispatch durations. The minimum drift plus penalty approach, abbreviated MDPP, balances dispatch duration against priority for customers who have waited longer.

The optimization is a complete binary assignment problem for one fixed epoch. Charging requirements enter through reported dispatch costs. Routing, battery management, vehicle rebalancing, future assignments, and queue evolution are not independent decisions in this optimization.

In the operating setting, a vehicle is idle whenever it is unassigned, including when it is charging. An assignment remains committed throughout travel to the customer and the passenger trip; newly arriving customers or newly available vehicles do not trigger reassignment. After dropping off a customer in a zone with a charging station, a vehicle connects automatically to a charger. After a drop-off elsewhere, it remains at that location until reassigned. These operating assumptions do not introduce additional assignment constraints.

## Sets and indices

- `\mathcal N_{\mathrm C}` is the finite set of customer-charge nodes, indexed by `c`. Its explicit enumeration is supplied through `customer_nodes`, an ordered array of unique, nonempty strings. The order determines waiting-time entries and dispatch-cost columns.
- `\mathcal N_{\mathrm V}` is the finite set of vehicle nodes, indexed by `v`. Its explicit enumeration is supplied through `vehicle_nodes`, an ordered array of unique, nonempty strings. The order determines dispatch-cost rows. This set is not automatically restricted to idle vehicles.

Customer and vehicle identifiers occupy separate namespaces. Neither set has a fixed cardinality, and empty sets are not explicitly excluded. There is no prescribed number of geographic zones or charge levels.

The contextual car-sharing graph is named `\mathcal G`. It contains the customer nodes, vehicle nodes, and arc set `\mathcal A`. An arc from a vehicle to a customer node exists only when the vehicle is idle. These directed arcs describe zone-to-zone endpoints rather than physical routes. The arc set is neither an input to the assignment optimization nor an eligibility mask for its variables.

## Parameters and input representation

Every snapshot requires `customer_nodes`, `vehicle_nodes`, `epoch`, `penalty`, `waiting_time`, and `dispatch_cost`.

- `t` is the fixed decision epoch, supplied as the integer field `epoch`. It denotes the beginning of a discrete interval that ends at the next epoch. Consecutive intervals have equal length, but their physical duration is not prescribed. The epoch is a label, not a decision or an optimization horizon.
- `V` is the dispatch-cost penalty constant, supplied through `penalty`. It is a finite, nonnegative number with no prescribed finite upper bound. Zero is admissible and must be retained exactly.
- `H_c(t)` is the observed waiting time of the head-of-line customer at node `c`, measured before entry into service. The field `waiting_time` contains one finite, nonnegative integer for every node in `\mathcal N_{\mathrm C}`, in customer-array order. There is no prescribed upper bound. An empty node has waiting time zero. Travel by the assigned vehicle after assignment is represented in the dispatch cost and is not added to this waiting-time observation.
- `\mathbf H(t)` names the collection of these waiting-time observations. It does not require another input array.
- `C_{vc}(t)` is the estimated dispatch duration from vehicle `v` to customer-charge node `c` at epoch `t`, including required charging before pickup. The field `dispatch_cost` is a complete rectangular array with one row per vehicle in `\mathcal N_{\mathrm V}` and one column per customer node in `\mathcal N_{\mathrm C}`, following the supplied array orders. Every entry is a finite, nonnegative number, and all cost entries use a common duration unit. No upper bound or distribution is prescribed.

Boolean values are not accepted as numerical inputs, including for the epoch and waiting-time integers. All array dimensions follow from the two explicit enumerations. The complete cost table is required even when `V` is zero. Missing entries, null values, nonnumeric annotations, infinity, and arbitrary penalties representing forbidden pairs are not valid replacements for reported costs. An incomplete table cannot be completed by guessing.

### Meaning of charging-inclusive costs

If a vehicle has enough charge to serve a customer-charge node and subsequently reach the nearest charging station after drop-off, its dispatch cost is the travel time to that node. Otherwise, the reported cost includes the required charging time in addition to travel time. Every vehicle is assumed capable of estimating and reporting costs for every customer-charge node.

The external road graph is named `\mathcal G_{\mathrm{roads}}`. Its intersection set is `\mathcal V`, and its road-segment set is `\mathcal L`. The subset `\mathcal V_{\mathrm S}` identifies the nearest intersections to charging stations without customers; the other part of the partition consists of the remaining intersections. The road-node set `\mathcal V` is distinct from the penalty constant `V`.

Without a charging requirement, costs are estimated using a single-source shortest-path search. When charging is required, the described route follows a shortest path to a charging station and then a shortest path from that station to the customer, with the station selected during the searches. Road topology and current traffic affect these estimates. Costs can be updated periodically, but no update interval is fixed. No algebraic battery-consumption law, charging-duration formula, or separate station-selection objective is specified, so the assignment problem accepts the reported costs directly.

## Decision variables

`y_{vc}(t)` is a binary assignment decision for every vehicle `v` in `\mathcal N_{\mathrm V}` and every customer node `c` in `\mathcal N_{\mathrm C}`, at the fixed epoch `t`. A value of one means that the vehicle is assigned to serve the head-of-line customer at that node; zero means that the pair is not selected.

These are the only optimization variables. A decision exists for every vehicle–customer combination, regardless of membership in `\mathcal A`.

## Objective

Minimize a dispatch-cost penalty minus a waiting-time reward.

For the cost penalty, consider every customer `c` in `\mathcal N_{\mathrm C}` and every vehicle `v` in `\mathcal N_{\mathrm V}`. Multiply `C_{vc}(t)` by the corresponding decision `y_{vc}(t)`, add these contributions over all pairs, and multiply the total by `V`.

For the waiting-time reward, consider every customer `c` in `\mathcal N_{\mathrm C}`. Add `y_{vc}(t)` over every vehicle `v` in `\mathcal N_{\mathrm V}`, multiply that total by `H_c(t)`, and add the resulting contributions over all customer nodes. Subtract this reward from the dispatch-cost penalty.

Thus, selecting a pair contributes its reported cost weighted by `V` and deducts the waiting time of its customer node. These contributions are determined entirely by the supplied parameters. Larger waiting times favor service, while larger weighted dispatch durations discourage costly assignments. When `V` is zero, dispatch costs have no effect on the objective. No division by `V`, positive replacement value, or secondary tie-breaking rule is imposed; every optimal binary assignment remains admissible.

## Constraints

### vehicle_capacity

For each vehicle `v` in `\mathcal N_{\mathrm V}`, add `y_{vc}(t)` over all customer nodes `c` in `\mathcal N_{\mathrm C}`. This total must be at most one. A vehicle can therefore receive at most one assignment at the current epoch and may remain unassigned.

### customer_capacity

For each customer node `c` in `\mathcal N_{\mathrm C}`, add `y_{vc}(t)` over all vehicles `v` in `\mathcal N_{\mathrm V}`. This total must be at most one. A customer-charge node can therefore receive at most one vehicle at the current epoch and may receive none. The assignment concerns its head-of-line customer.

### binary_assignment_domain

For every vehicle `v` in `\mathcal N_{\mathrm V}` and every customer node `c` in `\mathcal N_{\mathrm C}`, `y_{vc}(t)` must be either zero or one. Fractional assignments are excluded. This is the variable-domain declaration, not an additional linear constraint row.

## Exact assignment scope

The objective and all three constraint families use the full vehicle and customer index sets. Although the operating graph permits arcs only from idle vehicles, the assignment formulation has no arc-membership restriction, vehicle-availability constraint, or explicit exclusion of empty customer nodes. Accordingly, it does not filter these indices, fix their assignment decisions to zero, or encode exclusions through artificial costs. A complete reported cost table defines the numerical problem; no separate convention for nonexistent-arc costs is specified.

Neither capacity constraint requires an assignment. Partial assignments and the assignment with every decision set to zero are permitted. Analytically, that all-zero assignment is feasible and has objective value zero. Because `V` and the reported costs are nonnegative, the optimal objective cannot be below the negative of the total observed waiting time over `\mathcal N_{\mathrm C}`, and it cannot exceed zero. These are mathematical properties, not claims of numerical testing or solver execution.

## Derived service controls and external queue state

Let `y^{\mathrm{MDPP}}_{vc}(t)` denote any optimal assignment, without assuming uniqueness. For each customer node `c` in `\mathcal N_{\mathrm C}`, obtain `x^{\mathrm{MDPP}}_c(t)` by adding these optimal assignment values over all vehicles in `\mathcal N_{\mathrm V}`. The customer-capacity constraint and binary assignment domain make this derived control binary. It records whether the node's head-of-line customer is served. It is an output computed from the assignment, not an independent decision or another optimization constraint.

An external queue process uses this derived value as `x_c(t)`. The other state-process quantities are as follows:

- `\chi_c(t)` is a binary occupancy indicator: zero for an empty node and one for an occupied node.
- `x_c(t)` is the binary service control: one when the head-of-line customer is served at the current epoch and zero otherwise.
- `\tau_c` is the inter-arrival duration between the head-of-line customer and the following customer. Its name has no time subscript.
- `A_c(t)` is the number of arrivals during the interval beginning at `t` and ending at the next epoch. It is either zero or one.
- `H_c(t+1)` is the waiting-time state at the next epoch.

For every node `c` in `\mathcal N_{\mathrm C}`, the external update follows these cases:

- If `\chi_c(t)` is zero, both `H_c(t)` and `\tau_c` are zero, and `H_c(t+1)` takes the value of `A_c(t)`.
- If `\chi_c(t)` is one and `x_c(t)` is zero, `H_c(t+1)` is the current waiting time increased by one.
- If `\chi_c(t)` is one and `x_c(t)` is one, first increase the current waiting time by one and then subtract `\tau_c`. Use the resulting value for `H_c(t+1)` unless it is negative, in which case use zero. This clipping is the positive-part operation.

For an occupied node, the stated integer domain for `H_c(t)` and `\tau_c` is `\mathbb Z_+`. Whether this occupied-state notation includes zero is not settled, so no additional convention is imposed. The snapshot input retains the overall nonnegative-integer waiting-time domain.

An arrival during the current interval joins the queue at the next epoch with waiting time one. When the head-of-line customer is served, the updated waiting time belongs to the following customer, or is zero if that customer has not yet arrived. The latter situation occurs when `\tau_c` exceeds the current waiting time increased by one. No occupancy-transition equation is specified, and a waiting-time snapshot alone does not certify an entire queue history.

In the supporting stochastic interpretation, `\lambda_c` is both the per-interval arrival probability and the mean of the binary arrival count, so it lies between zero and one inclusive. Inter-arrival times are described as geometric with mean given by the reciprocal of `\lambda_c`; a finite reciprocal mean requires a strictly positive arrival rate. No zero-rate convention or complete temporal or cross-node independence specification is provided. These stochastic quantities and queue histories are not required assignment inputs, and no second-moment performance relation is imposed on them by this optimization.

## Model boundaries and size

There is one binary variable per vehicle–customer combination, one linear capacity row per vehicle, and one linear capacity row per customer node. Each variable appears in two capacity rows and has one objective-coefficient position, which may be numerically zero. Derived service controls add no variables or rows.

The model remains the full binary minimization at one epoch. It does not include a linear relaxation, an alternative maximization objective, event-specific subproblems, a multistage horizon, or rebalancing. Example fleet sizes, zone counts, charge-level counts, charging-station counts, penalty values, time units, and cost-update periods do not impose general restrictions.
