# Integrated sample-average truck–drone routing and waiting-time model

## Scenario and formulation

A fleet of homogeneous truck–drone pairs delivers parcels from a single depot to customers with soft service windows. Road conditions make truck travel speeds uncertain, while drone speed is constant. Each customer receives service exactly once. Some customers require truck service; eligible customers may receive drone service. A drone can serve several customers during one flight and can undertake several flights along its truck’s route, with different launch and retrieval locations.

Each pair carries all parcels assigned to its truck and drone. Drone flights are limited by payload and battery capacity. At a rendezvous, the vehicles wait for each other as required. Customer locations have drone aprons, so drone waiting consumes negligible energy. Retrieval provides a fully charged replacement battery. Customer service begins immediately on arrival; trucks may wait after service and before departure, including at the depot. Early service, late service, and late depot return incur penalties.

The selected formulation is the complete integrated sample-average model (21). Routing, assignments, deployment, payload, and energy decisions are shared by all scenarios. Waiting and timing decisions depend on the sampled scenario. Equal-weight sampled penalties approximate expected penalties; this approximation is not an exact replacement of the underlying expectation. The model includes the constraint families described below and the inherited variable domains. Ordering constraints (9a) and (9b) are excluded, while their declared relative-position variables retain their domains.

## Sets and indices

- `N` is the node set: the starting-depot copy, customers numbered from one through `n`, and the ending-depot copy numbered one beyond `n`. Both depot copies represent the same physical location.
- `N_c` contains the `n` customers.
- `N_d` is an explicitly supplied subset of `N_c` containing drone-eligible customers. Customers outside `N_d` require truck service. Eligibility does not require drone assignment and is not determined solely by demand.
- `N_s` contains the starting-depot copy and all customers, providing possible arc origins.
- `N_e` contains all customers and the ending-depot copy, providing possible arc destinations.
- `A` contains every directed arc from a node in `N_s` to a distinct node in `N_e`. No self-arcs or arcs entering the starting depot exist. The direct arc between the depot copies is included.
- `K` is the finite set of available homogeneous truck–drone pairs, indexed by `k`.
- `\Xi` is a finite, nonempty set of sampled scenarios, indexed by `\xi`. Each identifier represents a complete realization of truck speeds on every arc. Identical realized values retain separate identifiers and their original multiplicities.
- `i` and `j` denote nodes. `i'` and `j'` are local summation indices where used. A locally bound index inside a sum does not replace an external arc endpoint.

## Parameters and sampling

- `n` is the customer count. It determines node labels, the deployment-linkage coefficient, and relative-position bounds.
- `r_{ij}` is the Manhattan truck distance on an arc in `A`, measured in kilometres. `\hat r_{ij}` is the Euclidean drone distance on the same arc. Both are fixed. In the coordinate-based input family, both arrays are derived from the same planar locations; the two depot copies have identical coordinates, giving their connecting arc zero distance. This input family is not an additional universal restriction on location data.
- `v_{ij}` is the stochastic truck speed on an arc, with distribution `F_{ij}`. Arc speeds are independent, and their distributions are known or estimated at planning time. Continuous and discrete distributions are permitted. `\mathbf v` denotes the complete random speed vector; `\mathbf v^\xi` is its sampled realization. `v_{ij}^\xi` is the fixed realized arc speed in scenario `\xi`, measured in kilometres per hour.
- `\hat v` is the common constant drone speed, also measured in kilometres per hour.
- `|\Xi|` is the number of scenario identifiers. Every scenario receives the reciprocal of this count as its objective weight. Samples are neither merged nor pruned.
- `d_i` is the known parcel demand of customer `i` in `N_c`, measured in kilograms. `W` is the common truck capacity, and `\hat W` is the common drone payload capacity, also in kilograms.
- `B` is drone battery capacity, expressed in minutes. `B` and `\hat W` must permit their stated nonnegative variable intervals.
- `s_i` is truck service duration at customer `i` in `N_c`. `\hat s_i` is drone service duration at eligible customer `i` in `N_d`. `s^l` and `s^r` are the common launch and retrieval durations. These durations are measured in minutes. The selected annotated depot convention fixes `s_0` to zero.
- `e_i` and `l_i` are the lower and upper endpoints of customer `i`’s soft service window, in minutes. The lower endpoint cannot exceed the upper endpoint. Both depot copies have a window beginning at zero and ending at `l_{max}`, which is nonnegative. `l_{max}` is a penalty threshold rather than a hard return deadline. The fixed endpoint `e_i` is distinct from the energy variable `e_i^k`.
- `c` is truck operating cost per kilometre. `\hat c` is drone operating cost per minute. `c^0` is fixed cost per deployed pair. `c^e` and `c^l` are customer earliness and lateness penalties per minute. `c^k` is the depot-return lateness penalty per minute for pair `k`. For every pair, `c^k` is strictly greater than `c^l`, and `c^l` is strictly greater than `c^e`. This ordering alone does not impose nonnegativity on the rates. Nonnegative cost choices used in a numerical input family are not extra universal model constraints.
- `M` is the single common positive, sufficiently large coefficient used in the conditional bounds. No numerical value or verified sufficient bound is established. A soft return threshold does not supply a hard upper bound on timing variables.

A permitted finite-discrete input construction specifies strictly increasing positive speed support values, positive probabilities totaling one, and a recorded uniform draw for every arc and scenario. Each sampled speed is the first support value whose cumulative probability strictly exceeds its draw. This construction preserves independence across arcs; independent sampling across scenarios is an additional input-generation choice. It instantiates discrete distributions rather than approximating an independently fixed continuous distribution. Positive sampled speeds and positive drone speed avoid undefined travel divisions. No convention is supplied for zero-speed denominators.

Throughout the formulation, truck travel duration is obtained by dividing `r_{ij}` by `v_{ij}^\xi`, and drone travel duration by dividing `\hat r_{ij}` by `\hat v`. These divisions are retained without multiplying by sixty, despite the stated kilometre, hour, and minute units. No unit conversion or unit relabeling is incorporated.

## Decision variables and domains

### Common first-stage variables

- `x_{ij}^k`, `y_{ij}^k`, and `\hat y_{ij}^k` are binary for every arc in `A` and pair `k` in `K`. They indicate, respectively, truck travel with its drone aboard, independent truck travel, and independent drone travel. They are undefined outside `A`.
- `z_i^k` is binary for every customer `i` in `N_c` and pair `k` in `K`; it indicates drone service by that pair. Its declared domain includes truck-only customers, whose assignments are forced to zero by the service constraints.
- `u^k` is binary for each pair `k` in `K` and indicates deployment.
- `e_i^k` is continuous, between zero and `B`, for nodes `i` in `N_s` and pairs `k` in `K`, covering the energy-row occurrences. It records cumulative drone energy consumed upon leaving a node during a flight.
- `w_i^k` is continuous, between zero and `\hat W`, for nodes `i` in `N_s` and pairs `k` in `K`, covering the payload-row occurrences. It records remaining drone payload after visiting a node. Its upper bound supplies the drone capacity restriction.
- `\lambda_i^k` is an integer between one and `n`, inclusive, for customers `i` in `N_c` and pairs `k` in `K`. It denotes relative visit position but has no operative constraint occurrence after exclusion of (9a) and (9b).

The node ranges for energy and payload cover their occurrences; they do not add ending-depot components or initialization equations.

### Scenario-dependent variables

For every `\xi` in `\Xi`:

- `\omega_i^{k,\xi}` is nonnegative continuous truck waiting time after service and before departure, for `i` in `N_s` and `k` in `K`.
- `\tau_i^{k,\xi}` and `\hat\tau_i^{k,\xi}` are nonnegative continuous truck and drone arrival times, for `i` in `N_e` and `k` in `K`.
- `\varphi_i^\xi` is nonnegative continuous service-start time, for `i` in `N_s`.
- `\bar\tau_i^{k,\xi}` is nonnegative continuous retrieval-readiness time, for `i` in `N_s` and `k` in `K`.
- `\delta_i^{-,\xi}` and `\delta_i^{+,\xi}` are nonnegative continuous service-earliness and service-lateness amounts, for `i` in `N_c`.
- `\delta^{k,\xi}` is nonnegative continuous depot-return lateness for pair `k` in `K`, subject to the conditional lower bounds below.
- `\alpha_i^\xi` and `\beta_i^\xi` are binary earliness and lateness branch selectors, for `i` in `N_c`.
- `\gamma_i^{k,\xi}` is a binary retrieval-readiness selector, for `i` in `N_c` and `k` in `K`. The constraints select truck service completion when it is one and drone arrival when it is zero. They do not impose an additional comparison based only on vehicle arrival times.

The nonnegative continuous scenario variables have no separate finite upper domains. Bounds implied by the displayed constraint families still apply. No tie-breaking restrictions are added for the binary timing selectors.

## Objective (21)

Minimize the combined operating, deployment, and average scenario-penalty cost:

- For every pair `k` in `K` and arc in `A`, charge `c` times `r_{ij}` for each selected truck traversal indicated by `x_{ij}^k` or `y_{ij}^k`, then total these charges.
- For every pair and arc, include the drone flight duration obtained from `\hat r_{ij}` and `\hat v` when `\hat y_{ij}^k` is selected. Also include `\hat s_i` for every eligible customer `i` in `N_d` assigned through `z_i^k`. Charge `\hat c` on the combined flight and drone-service durations.
- For each pair in `K`, charge `c^0` when `u^k` indicates deployment.
- Within each scenario in `\Xi`, total customer earliness charges using `c^e` and `\delta_i^{-,\xi}`, customer lateness charges using `c^l` and `\delta_i^{+,\xi}` over `N_c`, and return-lateness charges using `c^k` and `\delta^{k,\xi}` over `K`. Average these scenario totals with equal weights.

The routing vector `\boldsymbol\theta` groups only `x_{ij}^k`, `y_{ij}^k`, and `\hat y_{ij}^k`; `z_i^k` remains a common first-stage decision. The recourse value `Q` in definition (13) is the minimum scenario penalty under the timing constraints and inherited scenario domains for fixed routing and a fixed speed realization. Its decisions are included directly in this integrated formulation, so it introduces no additional objective.

## Constraint-reading conventions

Every arc-bearing row and every arc sum is restricted to its own directed arc in `A`. An incoming sum at the starting depot is empty and has value zero. No off-arc variables or distances are created. References below to incoming or outgoing totals always use these filters.

Every constraint from `14_lower` through `20c_upper` is imposed for every scenario `\xi` in `\Xi`, in addition to its stated node and pair indices. The finite bounds involving `M` remain imposed even when a routing or timing branch is inactive.

The customer-arrival scope in `7b_source_supported_customer_arrival_scope` is an annotated correction to the conflicting outer index. The zero value of `s_0` is an annotated depot-service convention. Neither convention fixes depot service-start or readiness decisions. In particular, `\varphi_0^\xi` and `\bar\tau_0^{k,\xi}` remain nonnegative decisions, and customer readiness constraints are not extended to the depot.

## Routing, service, and deployment constraints

### 2a_departure

For every `k` in `K`, total `x_{0i}^k` and `y_{0i}^k` over destinations `i` in `N_e` and require exactly one. Every available pair has one truck departure from the starting-depot copy, regardless of its deployment indicator.

### 2a_return

For every `k` in `K`, total `x_{i,n+1}^k` and `y_{i,n+1}^k` over origins `i` in `N_s` and require exactly one. This supplies one truck return to the ending-depot copy, including the possible direct depot-copy arc.

### 2b_departure

For every `k` in `K`, total `x_{0i}^k` and `\hat y_{0i}^k` over `i` in `N_e` and require exactly one. The drone leaves the starting depot either aboard its truck or independently.

### 2b_return

For every `k` in `K`, total `x_{i,n+1}^k` and `\hat y_{i,n+1}^k` over `i` in `N_s` and require exactly one. The drone returns to the ending depot either aboard its truck or independently.

### 3a

For every customer `j` in `N_c` and pair `k` in `K`, the incoming total of `x_{ij}^k` and `y_{ij}^k` from `i` in `N_s` must equal the outgoing total of `x_{ji}^k` and `y_{ji}^k` to `i` in `N_e`. This conserves truck flow at each customer.

### 3b

For every customer `j` in `N_c` and pair `k` in `K`, the incoming total of `x_{ij}^k` and `\hat y_{ij}^k` from `i` in `N_s` must equal the outgoing total of `x_{ji}^k` and `\hat y_{ji}^k` to `i` in `N_e`. This conserves drone flow, including carriage aboard the truck.

### 4

For every `i` in `N_d` and `k` in `K`, the incoming total of `\hat y_{ji}^k` from `j` in `N_s`, together with the outgoing total of `\hat y_{ij}^k` to `j` in `N_e`, must be at least twice `z_i^k`. A drone-service assignment therefore requires sufficient incident independent-drone travel.

### 5a

For every customer `j` in `N_c`, combine all incoming truck traversals `x_{ij}^k` and `y_{ij}^k` from `i` in `N_s` across `k` in `K`, then add all drone assignments `z_j^k` across `K`. Require the resulting total to be exactly one, enforcing one service per customer.

### 5b

For every customer `j` in `N_c` outside `N_d`, the incoming total of `x_{ij}^k` and `y_{ij}^k` over origins `i` in `N_s` and pairs `k` in `K` must be exactly one. Together with `5a`, this requires truck service and excludes drone assignment for these customers.

### 6a

For every customer `i` in `N_c` and pair `k` in `K`, the outgoing total of `\hat y_{ij}^k` over `j` in `N_e`, reduced by `z_i^k`, cannot exceed the outgoing total of `y_{ij}^k` over the same destinations. This links independent-drone departure at a customer without drone service to independent truck departure.

### 6b

For every customer `i` in `N_c` and pair `k` in `K`, the incoming total of `\hat y_{ji}^k` over `j` in `N_s`, reduced by `z_i^k`, cannot exceed the incoming total of `y_{ji}^k` over the same origins. This provides the corresponding linkage for arrivals.

### 7a

For every customer `i` in `N_c`, total `\hat y_{ij}^k` over all pairs `k` in `K` and destinations `j` in `N_e`. This total cannot exceed one, limiting independent-drone departures at that customer.

### 7b_source_supported_customer_arrival_scope

For every customer `i` in `N_c`, total `\hat y_{ji}^k` over all pairs `k` in `K` and origins `j` in `N_s`. This total cannot exceed one, limiting independent-drone arrivals at that customer. The outer index is the arrival customer `i`.

### 8

For every pair `k` in `K`, count its truck arrivals at customers using `x_{ji}^k` and `y_{ji}^k` over origins `j` in `N_s` and customer destinations `i` in `N_c`, then add its drone assignments `z_i^k` over `N_d`. This total cannot exceed `n` multiplied by `u^k`. Serving any customer therefore requires deployment, without removing the depot departure and return requirements for available pairs.

## Capacity, payload, and endurance constraints

### 10

For every pair `k` in `K`, total each customer demand `d_j` weighted by its incoming truck selections `x_{ij}^k` and `y_{ij}^k`, over origins `i` in `N_s` and customers `j` in `N_c`. Add `d_i` for each drone assignment `z_i^k` over `i` in `N_d`. The total cannot exceed `W`, so the truck initially carries all parcels assigned to its pair.

### 11a_lower

For every `i` in `N_s`, `j` in `N_d`, and `k` in `K` whose directed arc belongs to `A`, start with `w_i^k` reduced by `d_j`. Further reduce this by `M` multiplied by the amount remaining after subtracting `\hat y_{ij}^k` and `z_j^k` from two. Require `w_j^k` to be at least this result. This is the lower bound on payload after the potential delivery.

### 11a_upper

For the same node and pair scope, `w_j^k` cannot exceed `w_i^k` reduced by `d_j` and increased by `M` multiplied by the amount remaining after subtracting `\hat y_{ij}^k` and `z_j^k` from two. Together with `11a_lower`, this deducts exactly the delivered demand when the arc and drone assignment are selected, while retaining both finite bounds otherwise.

### 11b

For every `j` in `N_d`, `i` in `N_e`, and `k` in `K` with an arc from `j` to `i` in `A`, form a multiplier by starting at two, subtracting the incoming independent-truck total `y_{j'i}^k` over `j'` in `N_s`, and subtracting `\hat y_{ji}^k`. The payload `w_j^k` cannot exceed `M` times this multiplier. A selected drone retrieval movement with an independent truck arrival forces the preceding payload to zero.

### 12a

For every `i` in `N_s` and `k` in `K`, start at two, subtract the outgoing independent-truck total `y_{ij}^k` over `j` in `N_e`, and subtract the outgoing independent-drone total `\hat y_{ij}^k` over `j` in `N_d`. The energy `e_i^k` cannot exceed `B` multiplied by this result. Together with nonnegativity, this resets cumulative flight energy to zero when both departure totals are one.

### 12b_lower

For every `i` in `N_s`, `j` in `N_d`, and `k` in `K` with an arc in `A`, add to `e_i^k` the drone travel duration determined by `\hat r_{ij}` and `\hat v`, then add `\hat s_j`. Reduce this total by `M` times the amount remaining after subtracting `\hat y_{ij}^k` and `z_j^k` from two. Require `e_j^k` to be at least the result, providing the lower energy-transition bound.

### 12b_upper

For the same node and pair scope, `e_j^k` cannot exceed `e_i^k` plus the drone travel duration determined by `\hat r_{ij}` and `\hat v`, plus `\hat s_j`, and plus `M` times the amount remaining after subtracting `\hat y_{ij}^k` and `z_j^k` from two. The two transition bounds accumulate flight and service consumption exactly when both selections are active.

### 12c

For every `i` in `N_d`, `j` in `N_e`, and `k` in `K` with an arc in `A`, add the drone travel duration determined by `\hat r_{ij}` and `\hat v` to `e_i^k`. Reduce that total by `M` times a multiplier formed by starting at two, subtracting `\hat y_{ij}^k`, and subtracting incoming `y_{i'j}^k` over `i'` in `N_s`. The result cannot exceed `B`. This includes the final travel to a retrieval location in the endurance limit when the indicated drone movement and truck arrival occur.

## Scenario-wise drone arrival constraints

### 14_lower

For every `i` in `N_d`, `j` in `N_e`, and `k` in `K` with an arc in `A`, add `\hat s_i` and the drone travel duration determined by `\hat r_{ij}` and `\hat v` to `\varphi_i^\xi`. Reduce the total by `M` times the amount remaining after subtracting `\hat y_{ij}^k` and `z_i^k` from two. The drone arrival `\hat\tau_j^{k,\xi}` must be at least this result, giving the lower arrival bound after drone service.

### 14_upper

For the same node and pair scope, `\hat\tau_j^{k,\xi}` cannot exceed `\varphi_i^\xi` plus `\hat s_i` and the drone travel duration determined by `\hat r_{ij}` and `\hat v`, increased by `M` times the amount remaining after subtracting `\hat y_{ij}^k` and `z_i^k` from two. Together, these bounds fix onward arrival after a selected drone delivery and flight.

### 15a_lower

For every `i` in `N_s`, `j` in `N_d`, and `k` in `K` with an arc in `A`, the reference time is `\bar\tau_i^{k,\xi}` plus `s^r`, `s^l`, and the drone travel duration determined by `\hat r_{ij}` and `\hat v`. Form the relaxation multiplier by starting at three, subtracting outgoing `y_{ij}^k` totaled over destinations in `N_e`, subtracting the selected arc’s `\hat y_{ij}^k`, and subtracting incoming `\hat y_{ji}^k` totaled over origins in `N_d`. The arrival `\hat\tau_j^{k,\xi}` must be at least the reference time reduced by `M` times that multiplier. This is the lower bound for retrieval followed by relaunch.

### 15a_upper

For every `i` in `N_s`, `j` in `N_d`, and `k` in `K` with an arc in `A`, `\hat\tau_j^{k,\xi}` cannot exceed the reference time defined in `15a_lower`, increased by `M` times its stated multiplier. This supplies the companion upper bound for the same retrieval and relaunch timing, retaining all three activation terms.

### 15b_lower

For every `i` in `N_s`, `j` in `N_d`, and `k` in `K` with an arc in `A`, the reference time is `\varphi_i^\xi` plus `s_i`, `s^l`, and the drone travel duration determined by `\hat r_{ij}` and `\hat v`. Form the relaxation multiplier by starting at two, subtracting outgoing `y_{ij}^k` totaled over destinations in `N_e`, subtracting the selected arc’s `\hat y_{ij}^k`, and adding incoming `\hat y_{ji}^k` totaled over origins in `N_d`. The arrival `\hat\tau_j^{k,\xi}` must be at least the reference time reduced by `M` times that multiplier. This is the alternative launch bound based on truck service completion.

### 15b_upper

For every `i` in `N_s`, `j` in `N_d`, and `k` in `K` with an arc in `A`, `\hat\tau_j^{k,\xi}` cannot exceed the reference time defined in `15b_lower`, increased by `M` times its stated multiplier. The incoming-drone total is added within this multiplier. At the starting depot, the truck-service contribution uses the zero value of `s_0`.

## Scenario-wise truck arrival constraints

### 16a_lower

For every arc from `i` to `j` in `A` and every `k` in `K`, the reference time combines `\bar\tau_i^{k,\xi}`, `s^r`, `\omega_i^{k,\xi}`, and the truck travel duration determined by `r_{ij}` and `v_{ij}^\xi`. Add `s^l` multiplied by the outgoing total of `\hat y_{ij}^k` to destinations in `N_d`. Form the relaxation multiplier by starting at two, subtracting the external arc selections `x_{ij}^k` and `y_{ij}^k`, and subtracting incoming `\hat y_{ji}^k` totaled over origins in `N_d`. Require `\tau_j^{k,\xi}` to be at least the reference time reduced by `M` times this multiplier. This accounts for retrieval, possible relaunch, waiting, and subsequent truck travel.

### 16a_upper

For every arc from `i` to `j` in `A` and every `k` in `K`, `\tau_j^{k,\xi}` cannot exceed the reference time defined in `16a_lower`, increased by `M` times its stated multiplier. Only `s^l` is multiplied by the outgoing-drone total; readiness, retrieval, waiting, and travel remain separate additive contributions.

### 16b_lower

For every arc from `i` to `j` in `A` and every `k` in `K`, the reference time combines `\varphi_i^\xi`, `s_i`, `\omega_i^{k,\xi}`, and the truck travel duration determined by `r_{ij}` and `v_{ij}^\xi`. Add `s^l` multiplied by the outgoing total of `\hat y_{ij}^k` to destinations in `N_d`. Form the relaxation multiplier by starting at one, subtracting the external arc selections `x_{ij}^k` and `y_{ij}^k`, and adding incoming `\hat y_{ji}^k` totaled over origins in `N_d`. Require `\tau_j^{k,\xi}` to be at least the reference time reduced by `M` times this multiplier. This provides the alternative truck departure timing based on service completion.

### 16b_upper

For every arc from `i` to `j` in `A` and every `k` in `K`, `\tau_j^{k,\xi}` cannot exceed the reference time defined in `16b_lower`, increased by `M` times its stated multiplier. The incoming-drone total is added within this multiplier. The starting-depot service contribution uses `s_0`, fixed to zero, without fixing the depot service-start decision.

## Scenario-wise service-start constraints

### 17a_lower

For every `i` in `N_d` and `k` in `K`, `\varphi_i^\xi` must be at least `\hat\tau_i^{k,\xi}` reduced by `M` times one minus `z_i^k`. This supplies the lower service-start link for drone assignment.

### 17a_upper

For every `i` in `N_d` and `k` in `K`, `\varphi_i^\xi` cannot exceed `\hat\tau_i^{k,\xi}` increased by `M` times one minus `z_i^k`. With `17a_lower`, drone-assigned service begins exactly on drone arrival.

### 17b_lower

For every `i` in `N_c` and `k` in `K`, start at one and subtract the incoming totals of `x_{ji}^k` and `y_{ji}^k` over `j` in `N_s`. Multiply the result by `M` and subtract it from `\tau_i^{k,\xi}`. The service start `\varphi_i^\xi` must be at least this value, linking service to a serving truck’s arrival.

### 17b_upper

For every `i` in `N_c` and `k` in `K`, `\varphi_i^\xi` cannot exceed `\tau_i^{k,\xi}` increased by `M` times the amount remaining after subtracting incoming `x_{ji}^k` and incoming `y_{ji}^k`, each totaled over `j` in `N_s`, from one. The two bounds require immediate service when this pair’s truck visits the customer.

## Scenario-wise depot-return lateness constraints

### 18a

For every `k` in `K`, reduce `\hat\tau_{n+1}^{k,\xi}` by `l_{max}` and by `M` times one minus the total of `\hat y_{i,n+1}^k` over `i` in `N_d`. Require `\delta^{k,\xi}` to be at least the result. This is the conditional lateness lower bound for an independent drone return from an eligible customer.

### 18b

For every `k` in `K`, reduce `\tau_{n+1}^{k,\xi}` by `l_{max}` and by `M` times the amount remaining after subtracting the totals of `x_{i,n+1}^k` and `y_{i,n+1}^k` over `i` in `N_c` from one. Require `\delta^{k,\xi}` to be at least the result. This is the conditional lateness lower bound for truck return from a customer. These return constraints impose neither a hard deadline nor an unconditional equality defining lateness.

## Scenario-wise earliness and lateness constraints

### 19a

For every `i` in `N_c`, the amount obtained by subtracting `e_i` from `\varphi_i^\xi` cannot exceed `M` times one minus `\alpha_i^\xi`. Selecting the earliness branch therefore places service no later than the lower window endpoint; the finite bound remains when the branch is unselected.

### 19b

For every `i` in `N_c`, `\delta_i^{-,\xi}` cannot exceed `M` multiplied by `\alpha_i^\xi`. Its nonnegative domain then forces zero earliness whenever the earliness branch is unselected.

### 19c_lower

For every `i` in `N_c`, `\delta_i^{-,\xi}` must be at least the lower window endpoint `e_i` reduced by `\varphi_i^\xi`. This captures the amount by which service precedes the desired window.

### 19c_upper

For every `i` in `N_c`, `\delta_i^{-,\xi}` cannot exceed `e_i` reduced by `\varphi_i^\xi` and increased by `M` times one minus `\alpha_i^\xi`. Together with the lower bound, this fixes the early deviation on the selected branch and preserves the finite restriction on the other branch.

### 19d

For every `i` in `N_c`, the amount obtained by subtracting `\varphi_i^\xi` from `l_i` cannot exceed `M` times one minus `\beta_i^\xi`. Selecting the lateness branch places service no earlier than the upper window endpoint.

### 19e

For every `i` in `N_c`, `\delta_i^{+,\xi}` cannot exceed `M` multiplied by `\beta_i^\xi`. Its nonnegative domain forces zero lateness when the lateness branch is unselected.

### 19f_lower

For every `i` in `N_c`, `\delta_i^{+,\xi}` must be at least `\varphi_i^\xi` reduced by `l_i`. This captures the amount by which service exceeds the upper window endpoint.

### 19f_upper

For every `i` in `N_c`, `\delta_i^{+,\xi}` cannot exceed `\varphi_i^\xi` reduced by `l_i` and increased by `M` times one minus `\beta_i^\xi`. Together with its lower bound, this fixes the late deviation on the selected branch while retaining the other branch’s finite restriction.

### 19g

For every `i` in `N_c`, at most one of `\alpha_i^\xi` and `\beta_i^\xi` may be one. Early and late branches cannot be selected simultaneously. No additional branch choice is prescribed at a window endpoint.

## Scenario-wise retrieval-readiness constraints

### 20a

For every `i` in `N_c` and `k` in `K`, reduce `\hat\tau_i^{k,\xi}` by `\tau_i^{k,\xi}` and `s_i`. The result cannot exceed `M` times one minus `\gamma_i^{k,\xi}`. Selecting the truck-completion branch requires drone arrival no later than truck service completion.

### 20b_lower

For every `i` in `N_c` and `k` in `K`, `\bar\tau_i^{k,\xi}` must be at least `\hat\tau_i^{k,\xi}`. Retrieval readiness cannot precede drone arrival.

### 20b_upper

For every `i` in `N_c` and `k` in `K`, `\bar\tau_i^{k,\xi}` cannot exceed `\hat\tau_i^{k,\xi}` increased by `M` multiplied by `\gamma_i^{k,\xi}`. When the selector is zero, readiness is fixed to drone arrival; when it is one, the stated finite upper bound remains.

### 20c_lower

For every `i` in `N_c` and `k` in `K`, `\bar\tau_i^{k,\xi}` must be at least `\tau_i^{k,\xi}` plus `s_i`. Retrieval readiness cannot precede completion of truck service.

### 20c_upper

For every `i` in `N_c` and `k` in `K`, `\bar\tau_i^{k,\xi}` cannot exceed `\tau_i^{k,\xi}` plus `s_i`, increased by `M` times one minus `\gamma_i^{k,\xi}`. When the selector is one, readiness is fixed to truck service completion. Together, the readiness constraints select the later of drone arrival and truck service completion while retaining their finite restrictions. They apply to every customer and pair, without restricting their scope to selected rendezvous locations, and impose no depot readiness relation.

## Formulation qualifications

The specified arc restrictions, corrected customer-arrival scope, and annotated depot-service convention are part of this selected formulation. The complete integrated sample-average model is retained, including all scenario blocks and otherwise inactive finite bounds. No rolling-horizon initialization, additional ordering constraints, hard service windows, or finite planning horizon is introduced. A maximum relation alone would not preserve all finite restrictions in the readiness rows. No numerical compilation, feasible witness, optimization result, or completed model audit is established by the supplied formulation.

## Scope of the supplied results

A solution specifies the complete deployment, routing, service, payload and scenario-time decisions. All rows use the finite large constant in the instance. The three small cases carry native optimality results. The other seven have verified feasible assignments, including three time-limited incumbents and four reconstructed assignments.
