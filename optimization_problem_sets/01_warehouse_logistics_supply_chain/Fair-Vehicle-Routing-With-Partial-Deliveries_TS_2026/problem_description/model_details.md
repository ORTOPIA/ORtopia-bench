# Fair stochastic vehicle routing with partial deliveries

Each of the ten supplied networks has directed travel costs and independent customer demands with the same two positive possible quantities. A route must be selected in its entirety. Its eligibility follows from the printed collective fill recursion. On these inputs integer shipments attain the same cutoff in route length as continuous shipments. The cover still ranges over every eligible customer order; its cost sums the depot departure, inter-customer arcs and return arc.

## Scenario and formulation

A homogeneous vehicle fleet delivers goods from a depot to customers whose demands are uncertain. Applications include humanitarian distribution and food rescue, where available supplies may require partial deliveries. A customer's fill rate is the proportion of its realized demand supplied. Routes are planned before demands are known. Each customer's demand becomes known only upon arrival, and the allocation to that customer is decided without knowing the demands of customers still to be visited.

The selected formulation is the CFR full-route set-partitioning model. It minimizes transportation cost while visiting every customer exactly once through routes that meet a target collective fill rate. The collective fill rate has an expected-minimum-service interpretation, but its operative definition is the precise recursion described below. The complete feasible-route set is used.

The allocation domain and remaining-capacity state domain are incompletely specified. These omissions are preserved and prevent complete construction of the route coefficients and feasible-route set in general.

## Sets, routes, and indices

- `G` is the complete directed graph with vertex set `V` and arc set `A`.
- `V` contains the integer vertex labels from zero through `n`. Vertex zero is the depot.
- `V'` contains the customer labels from one through `n`.
- `A` contains a directed arc from every vertex `i` to every distinct vertex `j` in `V`. Self-arcs are excluded.
- `r` identifies an ordered route. Its vertex sequence begins with `i_0`, continues through customers `i_k`, and ends with `i_{m+1}`. Both endpoint vertices are the depot.
- `m` is the number of customers on a route. Candidate routes contain between one and `n` customers, and their interior customer labels are distinct. Empty routes are outside this representation.
- `k` indexes customer positions from one through `m`. The recursive allocation calculation applies at every position before the last, and the terminal evaluation applies at position `m`.
- `A(r)` is the set of directed arcs connecting consecutive vertices of route `r`, including its departure from and return to the depot.
- `R` is the full set of candidate routes admitted by the collective-fill-rate requirement. Every admitted ordered sequence must be included. Different orders of the same customers remain distinct candidates.
- `d` indexes positive integer demand realizations, beginning at one and continuing without a general upper bound.

## Parameters and fixed coefficients

### Primary data and demand assumptions

- `n` is the customer count and determines the graph and route universe. The specified nonempty instance family uses a positive integer customer count; no universal numerical maximum is imposed.
- `c_{ij}` is the fixed traversal cost of the directed arc from `i` to `j`, for every arc in `A`. The specified numerical encoding uses finite real values. No sign, symmetry, triangle-inequality, or metric restriction is supplied.
- `Q` is the common vehicle capacity and the initial remaining capacity for each route evaluation. No general integrality requirement, universal upper bound, or complete admissible capacity-state domain is specified.
- `F` is the fixed target fill rate used to admit routes into `R`. The numerical encoding supplies a finite threshold, but the specification does not impose an explicit admissible interval.
- `\xi_i` is the random demand of customer `i`, for every customer in `V'`. Demands are independent and identically distributed. They take values in the natural-number domain `\mathbb N`, with zero demand having probability zero; consequently, all positive-probability realizations are positive integers.
- `\mathbb P` denotes probability. For each customer `i` and realization `d`, the demand probability mass is the probability that `\xi_i` takes that value. These masses come from the common demand law and are not independent input choices for different customers.
- `\mu_i` is the expected demand of customer `i`. Compute it by weighting each possible demand by its probability and adding the results. All customer means coincide under the common-law assumption. These means are descriptive quantities and do not directly appear in the route-selection objective or coverage constraints.

The specified finite-support input family represents the common demand law with a nonempty, strictly increasing list of positive integer demand values, a corresponding list of positive integer probability numerators, and one shared positive integer denominator. The two lists have the same length. The denominator equals the total of the numerators, and each probability is obtained by dividing its numerator by that denominator. Every demand value outside the supplied support, including zero, has probability zero. Every customer independently follows this same law.

Finite support is an instance-family choice, not a universal restriction on the general model. For this family, summing over the supplied support evaluates the expectations exactly because no positive-probability outcome is omitted.

### Derived route coefficients

- `c_r` is the transportation cost of route `r`, for every route in `R`. Obtain it by adding `c_{ij}` over every directed arc in `A(r)`.
- `a_{ir}` is the fixed customer-route incidence coefficient for customer `i` in `V'` and route `r` in `R`. It is one when the route visits that customer and zero otherwise.
- `{}_r` is the collective fill rate of candidate route `r`, obtained from the recursive evaluation below. The empty-base subscript notation is retained exactly. This coefficient determines route admission.

These coefficients and `R` must be derived from the graph, route sequences, capacity, demand law, and target as specified. Any stored copies must agree with those constructions; supplying an unverified route list or coefficient table does not resolve the missing evaluator domains.

## Decision variables and local evaluation quantities

For every route `r` in `R`, `y_r` is the binary route-selection decision. Its value is one when the route is selected and zero otherwise. These are the only decision variables of the set-partitioning master model.

Within route evaluation, `q` denotes remaining capacity and `x` denotes the allocation to the customer currently being visited. The allocation is optimized locally after observing `d`. Neither `q` nor `x` is an additional route-selection variable.

The internal function `f_{i_k}(q)` gives the expected fill rate at customer `i_k` with remaining capacity `q`. The internal function `v^r(k,q)` gives the recursively defined evaluation value for route `r` at customer position `k` with remaining capacity `q`. These functions are defined by the following procedure, rather than supplied independently.

## Collective-fill-rate evaluation

### Expected fill rate at one customer

For a fixed customer position `k` and remaining capacity `q`, construct `f_{i_k}(q)` by considering every positive integer demand realization `d`. For each realization, take the smaller of `q` and `d`, divide that quantity by `d`, and weight the resulting supplied proportion by the probability that `\xi_{i_k}` takes value `d`. Add those weighted proportions over all positive integer realizations.

Zero demand has probability zero and is excluded from the realization range, so this definition does not require a zero-demand division convention. Under the specified finite-support input family, only the supplied support values contribute.

### Terminal evaluation

For each fixed candidate route `r` and remaining-capacity state `q`, the value of `v^r(k,q)` at the last customer position `m` is the value of `f_{i_k}(q)` at that terminal customer and state. A route containing one customer uses this terminal evaluation directly at its initial capacity.

### Evaluation before the last customer

For each fixed candidate route `r`, each customer position `k` before the last, and each remaining-capacity state `q`, evaluate `v^r(k,q)` separately for every positive integer realization `d` of the current customer's demand.

For a particular realized demand, consider the local allocation `x` subject to the Printed local allocation upper bound. For each admissible allocation, divide `x` by `d` to obtain the current customer's supplied proportion. Subtract `x` from `q` to obtain the successor capacity, and evaluate the same route's continuation function at the next customer position with that successor capacity. Take the smaller of the current supplied proportion and this continuation value. Maximize that smaller value over the local allocations. Then weight the resulting maximum by the probability of the current realization and add these weighted maxima over all positive integer demand realizations.

This operation order is part of the definition: the minimum compares the current supplied proportion with an already expected continuation value; the local maximization occurs separately for each observed demand; and averaging over the current demand occurs afterward. An expectation of a different pathwise minimum is not an interchangeable definition.

### Initial evaluation and route coefficient

Evaluate backward from the last customer position to the first. The coefficient `{}_r` is the value of `v^r(k,q)` at the first customer position with initial capacity `Q`. Thus the defining evaluation retains the complete ordered customer sequence. Under the specified finite-support demand law, all expectations use every supported outcome with its exact probability.

## Objective

Minimize total transportation cost over the full route set `R`. For each route `r`, `y_r` determines whether its fixed cost `c_r` is counted. Add the costs of all selected routes. This is the objective identified as equation four in the formulation.

## Constraints

### Exactly-once customer coverage

For every customer `i` in `V'`, use `a_{ir}` and `y_r` across all routes `r` in `R` to count the selected routes visiting that customer. The count must be exactly one. Equivalently, add the incidence coefficient for every selected route and require the total to be one for that customer. This family contains one linear equality for each customer and ensures complete coverage without repeated visits across selected routes. It is the family identified as equation five.

### Binary route selection

For every route `r` in `R`, `y_r` can take only zero or one. Zero excludes the route and one selects it. These are variable-domain restrictions, identified as equation six, rather than additional linear equality rows.

### Route-admission predicate

For every nonempty elementary candidate route `r`, compare its recursively evaluated collective fill rate `{}_r` with the fixed target `F`. Admit the candidate into `R` if and only if its collective fill rate is at least the target. Together with the depot endpoints and distinct interior customers, this predicate defines the full feasible-route set. It is the requirement identified as equation three and is applied during construction of `R`, rather than imposed as an additional restriction on `y_r`.

### Printed local allocation upper bound

For each local maximization used to evaluate a candidate route `r`, at every customer position `k` before the last, every remaining-capacity state `q`, and every positive integer demand realization `d`, the local allocation `x` must not exceed the smaller of `d` and `q`. The bound limits allocation by both observed demand and remaining capacity. It belongs to the recursive coefficient evaluation and does not add a master-model variable or constraint row.

This upper bound does not specify a lower bound for `x`, whether allocations are integer or real, or the admissible domain of `q`.

## Mathematical scope and unresolved definitions

The lower bound and numerical domain of `x`, and the admissible state domain of `q`, remain unresolved. Initializing the state with `Q` and subtracting an allocation to obtain a successor state do not define those domains. No nonnegative allocation convention, integer or continuous allocation domain, finite state grid, or surrogate bound is supplied.

Consequently, the recursive coefficients and complete membership of `R` cannot generally be constructed or validated until those definitions are resolved. The described route-selection model is a finite binary linear model once the genuine full route set and coefficients are available; that fact does not complete the missing evaluator definition.

Fleet cardinality has no separate constraint. Capacity enters through route evaluation. The selected formulation includes no additional deterministic demand-capacity inequalities, recourse decisions, or algorithmic cuts. Experimental size limits and solver optimality gaps impose no model bounds or route-admission tolerance here.

Feasible service-qualified routes form an exact cover; the submitted directed travel cost must attain the recomputed minimum. Every optimum cover is accepted.
