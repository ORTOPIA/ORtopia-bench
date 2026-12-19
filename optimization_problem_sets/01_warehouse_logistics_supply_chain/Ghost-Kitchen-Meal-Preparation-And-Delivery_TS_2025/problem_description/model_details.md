# Ghost-kitchen integrated scheduling and delivery policy optimization

A ghost-kitchen facility houses several restaurants, each preparing one food type with dedicated cooks. A shared vehicle fleet delivers their meals. Customer orders arrive unpredictably over time and across locations. Coordinating preparation with consolidated delivery can reduce waiting and keep meals fresh, but a decision also changes the resources available for future orders.

The optimization selects a complete state-dependent policy for preparation scheduling and delivery planning. Its objective is the expected cumulative marginal delay. The formal action definition consists of A1 through A21 and the two action-recovery rules below. The policy, state definitions, costs, and transitions remain part of the same problem; the auxiliary action constraints have no separate objective.

The supplied definitions contain unresolved expression scopes, variable domains, recovery instructions, and transition rules. These qualifications are retained explicitly. Consequently, the complete mathematical record does not establish a unique executable optimization model without further resolution.

## Sets and indices

- `I` is the set of all possible order identities. Its members are unknown to the operating policy until their orders are revealed.
- `F` is the set of food types. Each food type corresponds to one restaurant kitchen, and every order contains exactly one food type prepared entirely in its corresponding kitchen.
- `C` is the set of cooks. For each `f` in `F`, `C^f` identifies the dedicated cooks for that food type. The notation `C_f` denotes the same subset. These subsets partition the cooks.
- `V` is the shared vehicle fleet. Vehicles are not partitioned by restaurant.
- `I_k` contains orders revealed by epoch `k` that have not yet departed for delivery, including `i_k` at an ordinary arrival epoch. The printed transition has the departure-boundary qualification described below.
- `I_{kf}` contains exactly those orders in `I_k` whose food type `f_i` is `f`.
- `k` indexes decisions from zero through `K`, inclusively. `K` is the random terminal decision index. Decisions include the initial decision, order-arrival decisions, and the final decision at `T^c`. Transitions run from epoch zero through the epoch immediately preceding `K`.
- `i` and `j` index orders, `f` indexes food types, `c` indexes cooks, and `v` indexes vehicles. Location `0` is the ghost-kitchen depot and is not an order.
- `t` and `t'` are the natural-number period indices used by the auxiliary action representation. Their introductory range runs from `t_k` through `T`, inclusively, but each row retains its own printed range. No time unit, rounding rule, historical extension, or convention about whether natural numbers include zero is specified.
- `\theta` denotes a trip, an ordered list of deliveries. `i_j^\theta` is its order in position `j`. In descriptions of travel along a trip, `l` indexes consecutive customer positions. The index `m` identifies a trip within a vehicle sequence, and `n` indexes ordered entries during action recovery.
- `\Omega` is the space of newly revealed stochastic information, including the special empty outcome.
- `\mathcal S` and `\mathcal S^x` are the predecision and postdecision state spaces. `\mathcal X(S_k)` is the integrated action space at state `S_k`, defined by all the action rows and recovery rules below. `\mathcal X` denotes the action domain used by the transition operator.
- `\Pi` is the domain of state-to-action policies. It is not restricted to a finite parameterization or to independently chosen actions for different histories.

## Parameters and information

Order capture begins at time zero and ends at `T^c`. Operations begin at time zero and extend to `T`. The capture endpoint is nonnegative, and `T` is strictly later than `T^c` and sufficiently large to permit fulfillment of placed orders. These horizons do not have a general integer restriction. The auxiliary timing rows also use exactly `T` as their implication coefficient.

For each revealed order `i`, `f_i` is its food type, `t_i^o` is its placement time, `t_i^p` is its known preparation duration, and `l_i` is its customer location. Placement times lie between zero and `T^c`, inclusively, and preparation durations are nonnegative real values. These attributes are inputs revealed with the order, not scheduling choices.

For each food type `f`, `\delta_f` is the freshness duration used by A5. No additional algebraic sign restriction is specified for this parameter. The real-valued parameter `\tau` is the promised duration from placement to delivery; exceeding it incurs delay cost rather than violating a hard deadline. The natural-number parameter `\kappa` is the maximum simultaneous order load of a vehicle. Whether the natural-number convention admits zero is unresolved; a positive-capacity input profile does not settle that general convention.

For every ordered pair of orders or depot locations, `t^t_{ij}` is the nonnegative travel time from the first location to the second. The table includes depot-to-customer, customer-to-customer, and customer-to-depot travel. No symmetry, triangle inequality, zero diagonal, or geographic conversion rule is imposed.

`W_{k+1}` supplies the next revealed order `i_{k+1}` and its food type, placement time, preparation duration, and destination. The joint probability law of arrivals and their attributes is known abstractly. It need not make these attributes independent. The empty outcome indicates that no further orders arrive. No current order `i_k` exists initially or at the terminal decision.

An optional finite-support input profile represents this law using a finite catalog of order atoms and complete arrival histories. Each atom has fixed catalog attributes that become available to the policy only upon realization. Each history lists distinct catalog identifiers in event order and has a positive rational probability; histories are distinct, their probabilities total one, and every catalog atom occurs in a positive-probability history. An empty history represents no arrivals. The proposed stochastic profile requires at least two histories. Its selected placement times are strictly increasing within the capture phase. These are instance choices, not universal restrictions or a sampled approximation of another demand law. Conditional next-event probabilities are obtained from the masses of histories sharing the observed prefix, and conditioning is evaluated only for positive prefix mass. All eligible histories and terminal decisions remain included.

## State data and decisions

The current cook plan contains `\psi_{kc}`, the ordered preparation sequence of cook `c`, and `\Psi_k`, the collection of these sequences. The scalar `t^s_{ki}` is the retained planned preparation start of order `i`, and `t^s_k` collects these starts. These plans originate in the previous decision and subsequent pruning. At an arrival epoch they exclude the newly revealed order.

The current vehicle plan contains `\Theta_{kv}`, the ordered trip sequence for vehicle `v`, and `\Theta_k`, the collection of vehicle sequences. Each trip lists its orders in delivery order. The scalar `t^d_{k\theta}` is a planned trip departure, and `t^d_k` collects these departures. The scalar `t^r_{kv}` is the vehicle's next return time, collected in `t^r_k`: it is the current time for an idle vehicle, otherwise the return time of its last trip departing before the current time. That already-departed trip itself is absent from the state.

The notation `\Theta_k` collects vehicle trip sequences, although departure definitions and the open-order transition also use it as though its members were individual trips. This collection-notation discrepancy is retained. Planned delay explicitly ranges over the union of the trip collections.

The decision variable `\pi` is a function in `\Pi`. At epoch `k`, it chooses the structured action `x_k`. Its four components are the updated cook sequences `\Psi_k^x`, updated preparation starts `t_k^{s,x}`, updated vehicle trip sequences `\Theta_k^x`, and updated departures `t_k^{d,x}`. Individual components include `\psi_{kc}^x`, `t_{ki}^{s,x}`, `\Theta_{kv}^x`, and `t_{k\theta}^{d,x}`. The sequence components are discrete ordered structures, not scalar integer variables. Start times range from the corresponding placement time through `T`, and departures range from the current time through `T`, subject to the appendix restrictions and their unresolved domains. Recovery links these times to auxiliary periods without imposing a separate rounding rule.

At an arrival decision, the action must integrate the new order and may reassign or reschedule other orders. At the terminal decision there is no new order to integrate. The operational interpretation includes dedicated-kitchen preparation, one preparation and delivery per order, preserved started work, nonoverlapping cook work, preparation before dispatch, vehicle availability, capacity, freshness, and elementary depot-to-depot trips. The exact selected formal conditions are the rows below; conflicting descriptive wording is not added as a stronger constraint.

The auxiliary decisions at each fixed state are:

- `z_{ict}` indicates that cook `c` starts preparing order `i` at period `t`. Its introduction uses compatible cook-order pairs, while A17 declares all cook-order pairs.
- `y_{ivt}` indicates that vehicle `v` departs at period `t` carrying order `i`. Multiple orders may share a departure under the printed rows.
- `q_{ijt}` indicates that order `j` immediately follows order `i` on a trip departing at period `t`. It has no vehicle index, and its declared domain includes self-pairs.
- `t_i^a` is the continuous customer arrival time for order `i`.
- `t_{vt}^r` is the continuous return time associated with vehicle `v` being dispatched at period `t`. Its introductory interpretation has no significance when no dispatch occurs, although the printed constraints can still involve it. It is distinct from the current-state return input `t_{kv}^r`.

## Objective

Minimize over `\pi` in `\Pi` the expectation, conditional on `S_0`, of the accumulated marginal costs `D^\Delta` for every epoch `k` from zero through `K`, including the terminal decision. Each cost uses the current state and the action selected by the policy at that state. The marginal-cost definition uses the printed name `D_k^\Delta`, with an epoch subscript absent from the objective's notation.

This is an optimization over the complete policy and its future consequences. Marginal costs may be negative. Neither a single-state action objective nor a value-function approximation replaces the policy objective.

## Policy, state, transition, and cost constraints

### Policy action

For every decision epoch from zero through `K`, `\pi` belongs to `\Pi` and assigns `x_k` to `S_k`. The action consists of `\Psi_k^x`, `t_k^{s,x}`, `\Theta_k^x`, and `t_k^{d,x}` and must belong to `\mathcal X(S_k)`. Identical states receive identical actions, including when reached through different histories. Future realizations cannot be exposed to the policy. A complete history distribution alone does not establish that the pruned state is Markov or justify independent history-node actions.

### Initial state

`S_0` has seven components: time zero followed by six empty collections. In particular, its return-time collection is empty; it is not replaced by a vehicle-indexed vector of zero return times.

### State definition (1)

At each epoch from zero through `K`, `S_k` belongs to `\mathcal S` and contains, in order, `t_k`, `I_k`, `\Psi_k`, `t_k^s`, `\Theta_k`, `t_k^d`, and `t_k^r`. These represent current time, open orders, cook sequences, preparation starts, vehicle trip sequences, departures, and next returns. They are determined by prior actions and revealed information, rather than independently generated data.

### Postdecision state

For every epoch from zero through `K`, `S_k^x` belongs to `\mathcal S^x`. It retains `t_k`, `I_k`, and `t_k^r`, and replaces the four plan components by `\Psi_k^x`, `t_k^{s,x}`, `\Theta_k^x`, and `t_k^{d,x}`. This state occurs after the action and before the next information outcome.

### Sequential evolution

For every epoch before `K`, the operator `S^M` takes `S_k`, `x_k`, and `W_{k+1}` and produces `S_{k+1}`. Its domains are the state, action, and information spaces, and its result is a predecision state. The following ordinary-arrival and terminal rules specify this evolution only to the extent that their printed definitions are resolved.

### Arrival-time update

For an ordinary arrival transition, `t_{k+1}` becomes the placement time `t^o_{i_{k+1}}` of the newly revealed order. This advances the decision clock to the next arrival.

### Open-order update

For an ordinary arrival transition, form `I_{k+1}` from orders on trips in `\Theta_k^x` whose chosen departure `t^{d,x}_{k\theta}` is strictly later than `t_{k+1}`, then include `i_{k+1}`. Orders on trips departing exactly at the next epoch are not retained by this rule. The printed use of the trip collection is preserved.

### Cook-schedule pruning

For each cook `c` in `C` at an ordinary arrival transition, obtain `\psi_{k+1,c}` by filtering `\psi_{kc}^x` to orders in `I_{k+1}`, preserving their order. Retain the preparation-start values of the surviving orders without modification. This removes departed orders from the stored cook plan.

### Vehicle-schedule pruning

For each vehicle `v` in `V` at an ordinary arrival transition, obtain `\Theta_{k+1,v}` by deleting from `\Theta_{kv}^x` exactly those trips whose departure `t^{d,x}_{k\theta}` is strictly earlier than `t_{k+1}`. Preserve the order and departure values of all remaining trips. A trip departing exactly at the next epoch remains here, in conflict with the open-order rule; no additional filtering resolves that discrepancy.

### Vehicle return update (4)

For every vehicle `v` in `V` at an ordinary arrival transition, consider each trip in `\Theta_{kv}^x` whose departure is strictly earlier than `t_{k+1}`. Its return candidate consists of its departure time, all travel between consecutive customers in the trip, and travel from the last customer to depot `0`. Set `t^r_{k+1,v}` to the greater of the next epoch time and the largest such return candidate.

The candidate omits travel from the depot to the first customer. No convention is specified when the candidate set is empty, and no explicit term carries forward a previously recorded return from an already-underway trip absent from the stored plan. Trips departing exactly at the next epoch are excluded. Independently establishing that a vehicle is idle supplies its current-time return through the state definition, but does not resolve the general update.

### Terminal event

When `W_{k+1}` is empty, the next decision is the terminal decision indexed by `K`, and `t_{k+1}` becomes `T^c`. Make the final action and then terminate the decision process. Operations may continue afterward to fulfill orders. The remaining terminal state components do not have a complete specified update, and there is no terminal new order to supply A15's lower endpoint. No artificial order, omitted terminal decision, or requirement to dispatch all orders before `T^c` is introduced.

### Planned delay (2)

For any current or updated plan, `D` uses its trip collection `\Theta` and departure collection `t^d`. Consider every trip `\theta` in the union of all vehicle trip collections and every order position `j` in that trip. Starting with the trip departure `t^d_\theta`, add travel times `t^t_{ij}` along consecutive customer pairs preceding that position. Subtract the placement time of `i_j^\theta` and the promise `\tau`. The order's contribution is the larger of zero and the resulting amount. Total these contributions over all positions and all trips.

For the first order, the preceding customer-to-customer travel total is empty and therefore zero. No depot-to-first-customer travel is included. Auxiliary arrival values `t_i^a` do not replace this definition.

### Marginal cost (3)

For each epoch from zero through `K`, calculate `D_k^\Delta` by taking the planned delay of `\Theta_k^x` and `t_k^{d,x}` and subtracting the planned delay of `\Theta_k` and `t_k^d`. An improved plan can therefore have negative marginal cost. The stated operational interpretation identifies accumulated marginal cost with realized total delay, but the unresolved printed definitions do not establish that identity for physical delivery times.

### Current preparation-start domain

For every previously scheduled order `i` in `I_k`, excluding the new order when one exists, `t^s_{ki}` lies between `t_i^o` and `T`, inclusively. This bounds the current retained schedule. It does not extend the time domain of `z_{ict}`.

### Current departure domain

For every trip addressed by the printed `\Theta_k` indexing, `t^d_{k\theta}` lies between `t_k` and `T`, inclusively. The discrepancy between a collection of vehicle sequences and a collection of individual trips remains unresolved.

### Current next-return domain

For each vehicle `v` in `V` in a populated state, `t^r_{kv}` lies between `t_k` and `T`, inclusively. It is the current next-return input, not the auxiliary dispatch-associated return. The separately specified empty initial return collection remains unchanged.

## Auxiliary action constraints

### A1

For each order `i` in `I_k`, total `y_{ivt}` over every vehicle `v` in `V` and the printed periods from `t_i^o` through `T`, inclusively. The total must be exactly one, assigning one dispatch to that order. The release-time lower endpoint is retained even where it refers to periods outside A18.

### A2

For each order `i` in `I_k`, total `z_{ict}` over cooks `c` in `C_f` and periods from `t_i^o` through `T`, inclusively. The total must be exactly one, assigning one compatible preparation start. Here `f` is supplied by the order's food type `f_i`; no separate row quantifier for it is printed. References outside A17 remain unresolved.

### A3

For each food type `f` in `F`, each cook `c` in `C_f`, and every period from `t_k` through `T`, total `z_{ict}` over orders `i` in `I_{kf}`. At most one may be active. This limits simultaneous starts for a cook; preparation nonoverlap also depends on A13.

### A4

For each order `i` in `I_k`, the printed left side first totals the period-weighted preparation indicators `z_{ict}` over cooks in `C_f` and periods from one through `T`. It then adds a separately printed term multiplying `t_i^p` by `z_{ict}`. The left side must not exceed the total period-weighted dispatch indicators `y_{ivt}` over vehicles in `V` and periods from one through `T`. The order's food type supplies `f`.

The intended role is preparation before dispatch. However, the separate duration term has no established binding for `c` and `t`. It is not silently moved inside the preceding totals or replaced by a completion-time expression. Thus this row does not specify an unambiguous scalar constraint as printed.

### A5

For each food type `f` in `F` and each order `i` in `I_{kf}`, form the preparation-completion total over cooks in `C_f` and periods from one through `T`: each contribution is the period plus `t_i^p`, weighted by `z_{ict}`. Subtract this total from `t_i^a`. The resulting ready-to-door duration must not exceed `\delta_f`.

This is the selected non-strict freshness condition. The accompanying operational wording instead requires a duration strictly less than the freshness limit; that differing boundary is recorded without adding a second, stricter constraint.

### A6

For every order `i` in `I_k`, vehicle `v` in `V`, and period from `t_k` through `T`, `t_{vt}^r` must be at least the arrival `t_i^a` followed by return travel `t^t_{i0}` when `y_{ivt}` is one. When `y_{ivt}` is zero, that same lower bound is reduced by exactly `T`. The inactive-case bound is retained rather than discarded. This connects a dispatched order to its vehicle's dispatch-associated return.

### A7

For every order `i` in `I_k`, vehicle `v` in `V`, and pair of periods `t'` and `t` from `t_k` through `T` with `t'` strictly earlier than `t`, constrain `t_{vt'}^r` using `y_{ivt}`. If that indicator is one, the earlier-period return must be no later than `t`. If it is zero, the return must be no later than `T`. This applies to every earlier period, not only to the immediately preceding trip or to periods with active departures.

### A8

For each vehicle `v` in `V` and period from `t_k` through `T`, total `y_{ivt}` over all orders `i` in `I_k`. The total cannot exceed `\kappa`, limiting the number of orders loaded on that vehicle's departure.

### A9

For each vehicle `v` in `V` and period from `t_k` through `T`, count its dispatched orders using `y_{ivt}` and reduce that count by one. The result cannot exceed the total of `q_{jit}` over all distinct ordered pairs of orders in `I_k` at that period. This adjacency total is global and is reused in every vehicle's row. No vehicle-specific adjacency total or additional flow and degree rules are substituted.

### A10

For every ordered pair `i` and `j` in `I_k`, including self-pairs, every vehicle `v` in `V`, and each period from `t_k` through `T`, twice `q_{jit}` cannot exceed the combined values of `y_{ivt}` and `y_{jvt}`. An active adjacency therefore requires both orders' indicators to be one for every vehicle covered by the row. The absence of a vehicle index on `q_{ijt}` is retained, including its restrictive interaction with unique dispatch in a multiple-vehicle instance.

### A11

For every pair of distinct orders `i` and `j` in `I_k` and each period from `t_k` through `T`, an active `q_{ijt}` requires `t_j^a` to be at least `t^t_{ij}` later than `t_i^a`. When the adjacency indicator is zero, the lower bound on the arrival-time difference is the same travel time reduced by exactly `T`. This is the printed adjacency timing row associated with sequencing and subtour elimination; its inactive bound remains present.

### A12

For each order `i` in `I_k`, vehicle `v` in `V`, and period from `t_k` through `T`, an active `y_{ivt}` requires `t_i^a` to be no earlier than departure period `t` followed by travel `t^t_{0i}` from the depot. When the indicator is zero, arrival is still bounded below by `t^t_{0i}`. The depot travel term is not deactivated.

### A13

For each food type `f` in `F`, order `i` in `I_{kf}`, cook `c` in `C_f`, and pair of periods `t'` and `t` from `t_k` through `T` with `t'` strictly earlier than `t`, form a total over orders `j` in `I_{kf}`. Each contribution is the earlier period `t'` plus duration `t_j^p`, weighted by `z_{jct'}`. If `z_{ict}` is one, this total cannot exceed the later period `t`; if it is zero, the total cannot exceed `T`. This is the printed cook-availability condition, including its inactive-case bound.

### A14

For every order `i` in `I_k`, every cook `c` in `C`, and every period from `t_k` through `t_i^o`, inclusively, fix `z_{ict}` to zero. Preparation is prohibited at the placement time as well as at the covered earlier periods. The inclusive endpoint is retained despite descriptive wording about periods before release.

### A15

For every order `i` in `I_k`, vehicle `v` in `V`, and period from the new order's placement time `t^o_{i_k}` through `t_i^o`, inclusively, fix `y_{ivt}` to zero. The lower endpoint is specifically the new order's placement time. The inclusive release endpoint remains. At termination no new order exists, leaving this row unresolved when terminal open orders require it.

### A16

For each cook `c` in `C` and each order `i` in the current sequence `\psi_{kc}`, consider its retained start `t_{ik}^s`. If that start is at or before `t_k`, fix `z_{ict}` to one at that exact start period. This preserves already-started preparation. The reversed order of indices in `t_{ik}^s`, compared with the state name `t_{ki}^s`, is retained. Earlier starts can refer outside A17's period domain.

### A17

Declare `z_{ict}` binary for every order `i` in `I_k`, every cook `c` in `C`, and every natural-number period from `t_k` through `T`, inclusively. Both zero and one are allowed. This declaration includes incompatible cook-order pairs, unlike the compatible-pair introduction. Eligibility data do not authorize deleting those entries or fixing them implicitly to zero. No values outside the declared period range are supplied.

### A18

Declare `y_{ivt}` binary for every order `i` in `I_k`, vehicle `v` in `V`, and natural-number period from the current vehicle return `t_{kv}^r` through `T`, inclusively. This lower endpoint is not merely `t_k`. Other rows' references to earlier entries have no supplied domain extension or implicit zero values.

### A19

Declare `q_{ijt}` binary for every ordered pair of orders in `I_k`, including self-pairs, and every natural-number period from `t_k` through `T`, inclusively. There is no vehicle index. The distinct-pair restrictions used elsewhere do not narrow this domain.

### A20

For each order `i` in `I_k`, constrain `t_i^a` to the closed interval from `t_k` through `T`. Arrival is continuous; no integer restriction is added.

### A21

For every vehicle `v` in `V` and period `t` in the printed current-time-to-`T` range, constrain `t_{vt}^r` to the closed interval from `t_k` through `T`. The period index retains the introductory natural-number context, while the return value itself is continuous. The introductory return-value interval instead begins at zero; the selected displayed domain begins at `t_k`, and the two statements are not combined into an altered domain.

## Action-recovery constraints

### Cook action recovery

For each cook `c` in `C`, collect selected preparation periods in increasing order as `t_c`, with entries `t_{cn}`. At each selected period, the total of `z_{ict}` over all orders in `I_k` must be exactly one. Collect the corresponding orders in `i_c`, with entries `i_n^c`, and use that sequence as `\psi_{kc}^x`. Give each corresponding order the recovered preparation start `t_{ik}^{s,x}` at its selected period `t_{cn}`. Together these determine `\Psi_k^x` and `t_k^{s,x}`.

The recovery text also contains the four-index name `z_{ictk}` although the introduced indicator has three indices. This defect, the all-order recovery selection versus compatible preparation restrictions, and the historical-period conflicts remain unresolved. Recovery does not supply missing values or repair the action domain.

### Vehicle action recovery

For each vehicle `v` in `V`, the stated recovery orders selected departure periods in `t_v`, with entries `t_{vn}`, and intends to use `y_{ivt}` and `q_{ijt}` to recover each ordered trip `\theta_{kvm}`. Each recovered trip receives its selected departure period as `t_{k\theta}^{d,x}`. Repeating this over vehicles is intended to produce `\Theta_k^x` and `t_k^{d,x}`.

The printed selection requires the total of `y_{ivt}` over open orders to be exactly one at selected departures, although A8 permits larger loads. It also refers to the cook-period sequence `t_c`, uses the malformed name `y_{i_n,c,t,k}`, and omits the departure-period index from `q_{i_n,i_{n+1}}`. These defects leave the full auxiliary-to-action mapping incomplete. The selection is neither imposed as a new singleton-trip restriction nor replaced by a positive-load condition, and no additional path-extraction rule is invented.

## Scope of the published instances

In these ten two-wave instances, orders observed before period one share the same first-period starts across all later histories with that observation. Orders that arrive later and the end of order capture occur before period two. No vehicle departs before order capture ends. The next departure must follow completion of preparation; in interpreting the unbound index in (A4), each order’s completion is its start plus its own preparation time. Historical starts are retained. The possible historical departure indicators in (A15) are all zero. The objective averages delay over the whole demand tree using its branch probabilities. The three sizes have 14, 30 and 62 decision-history nodes.

Two dedicated cooks, two vehicles, unit preparation, strictly ordered arrivals in a complete binary prefix tree of depth two to four, eighth-period data, a capture cutoff strictly between periods one and two and a horizon at most 12. Depot travel is positive, intercustomer travel at most one, and freshness minus depot-outward travel is in [0,1). These conditions force dispatch in the completion period. Supply a common first-period policy and each history’s cook/start and vehicle/departure assignments. The verifier computes terminal costs, feasible auxiliary times and the optimal expected delay.
