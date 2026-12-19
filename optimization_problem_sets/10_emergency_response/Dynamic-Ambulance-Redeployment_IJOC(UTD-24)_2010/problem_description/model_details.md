# Ambulance redeployment with six-basis approximate policy iteration

## Scenario and decision maker

An emergency medical service operates a fleet that responds to calls, provides treatment at the scene and transports patients to hospital when applicable. Immediately after an ambulance finishes at a hospital, the redeployment controller chooses a permissible base for that ambulance. The controller observes the state just after the current event and knows the applicable arrival and activity laws. The next event and future calls have yet to be realized. Dispatch to calls follows a fixed rule. The selected model pairs the original online stochastic policy objective with six-basis approximate policy iteration.

## Sets and indices

- `\mathscr B` is the finite set of permissible bases, including any other approved parking and rest locations. `b` identifies a base. `i` indexes the fleet from one through `N`, and `j` indexes the call slots from one through `M`.
- `R` is the measurable planar arrival region. Its partition consists of `L` mutually disjoint measurable subregions `R_l` whose union is `R`. `l` indexes them from one through `L`. In the effective Erlang rate, the inner index `k` also ranges over these subregions.
- `\mathscr R(s)` is the set of redeployment-eligible ambulances at state `s`. `\mathscr X(s)` is the set of feasible indexed action families. `\mathscr A(s)` is the set of dispatch-available ambulances. `\mathscr N_l(s)` is the set of available ambulances that meet the travel-time coverage test for subregion `l`.
- In the trajectory, `k` indexes successive post-event states starting at one. `n` indexes policy iterations starting at one. In the Erlang loss function, `n` instead counts servers, and `k` indexes terms from zero through that server count.
- `p` indexes the `P` bases and coefficients from one through six. `h` indexes the `H` one-event replications per candidate action. `q` indexes the `Q` whole-horizon replications per iteration. Within replication `q`, the recorded states are indexed by `k` from one through `K(q)`.

## Parameters and input data

- `N` and `M` are finite nonnegative integers. `N` is the fleet size. `M` is both the waiting-queue capacity and the number of indexed call slots. The number of subregions `L` is a positive finite integer. Each subregion `R_l` has a representative location `\rho_l`, which may be its center of mass.
- `T` is the finite nonnegative end of the planning interval, which starts at zero. The initial post-event state `s` is given. `\alpha` is a fixed discount factor from zero inclusive to one exclusive. If `\alpha` and the applicable time exponent are both zero, the discount evaluation requires a convention left unspecified. `\Delta` is a fixed finite response-time threshold in the common time units.
- `\Lambda(t,x,y)` is the known nonnegative, locally integrable intensity density of the space-time Poisson call process for nonnegative times `t` and locations in `R`. Here `x` and `y` are spatial coordinates. The resulting `\Lambda_l(t)` are finite where evaluated. The call-mark law supplies the applicable conditional priority probabilities, the urgency classification and the priority order used in dispatch.
- `d(\ell_1,\ell_2)` gives the finite, nonnegative deterministic travel time for each ordered location pair queried by the features. State locations, base locations and representatives use a common spatial reference. The known stochastic activity-duration laws cover applicable travel, scene service and hospital transfer, including turnout where modeled. They supply the conditional information needed for residual durations and the relevant dynamics supply positions in transit.
- If transport to hospital is possible, provide the applicable hospital-selection law. Provide the hospital locations used by that law or by hospital-related states. When the instance allows a no-transport outcome, supply its transport law and the applicable natural state update. The specification leaves the detailed update after a no-transport scene completion open. Conditional outcome probabilities are nonnegative and sum to one in each applicable case. Zero-probability outcomes are permitted. The laws retain any specified dependence, including dependence on call time or location.
- `\mu_l(t)` is the finite, strictly positive per-server service rate for the Erlang feature at each evaluated time. It can reflect scene and hospital service plus a travel-time allowance. `\kappa` is the finite, fixed multiplier used in the effective Erlang arrival rate. It may be below or above one and must yield nonnegative effective rates. Whenever an unscaled effective rate is positive, the multiplier must be nonnegative. Rate functions and travel-time inputs must support all applicable current and projected evaluations, including queries after `T`.
- `P` is fixed at six. `r^1` is the given initial vector of six real coefficients. `H` and `Q` are positive integer replication counts. `f` is the state transfer function and `\omega(s,x)` is its conditional random next-event input. The transition rule below defines their role and leaves the detailed operator symbolic.

## Decision variables

The state-feedback policy `\mu` chooses the action family `x(s)` at each admissible event state `s`. Its binary components `x_{ib}(s)` indicate whether eligible ambulance `i` is sent to base `b`. In a local comparison, `x` denotes one candidate action family. In a trajectory, `x_k` denotes the action at event `k`. These are representations of the same decisions. The policy is defined over an event-state domain with continuous quantities such as time.

In each policy-evaluation fit, `r` is the vector of six unrestricted real coefficients, with one `r_p` per basis `\phi_p(s)`. `r^n` induces the current approximate policy `\mu^n`. `r^{n+1}` is selected from the minimizers of the current fit.

## Objective

Choose `\mu` to minimize `J^\mu(s)`, the expected discounted count of late urgent calls conditional on the first state `s_1^\mu` being the given `s`. On each trajectory under `\mu`, consider every transition indexed by `k` from one onward, from `s_k^\mu` to `s_{k+1}^\mu` under the action selected at `s_k^\mu`. Weight its binary cost `c` by `\alpha` raised to the absolute clock time `\tau(s_k^\mu)` of the starting state. Add the weighted costs and then take the expectation over the stochastic trajectory. The expected count can be noninteger. The horizon cutoff governs which transitions can contribute. The sampled action and regression objectives below implement the selected approximation to this online policy problem.

## Feasibility, dynamics and cost

### Redeployment eligibility

At every admissible `s`, if `e(s)` records ambulance `i` finishing at a hospital, `\mathscr R(s)` contains exactly that ambulance. This applies to any fleet index `i`. At every other event `\mathscr R(s)` is empty. Ambulances already at a base or in transit do not receive a redeployment decision on account of those statuses.

### Binary action domain

For each `i` in `\mathscr R(s)` and each `b` in `\mathscr B`, `x(s)` contains one component `x_{ib}(s)`. That component takes value one when the ambulance is sent to the base and zero otherwise. These are all the action coordinates at `s`.

### One base per eligible ambulance

For each `i` in `\mathscr R(s)`, the total of `x_{ib}(s)` over all `b` in `\mathscr B` must be exactly one. Together with the binary domain, this defines `\mathscr X(s)`. When one ambulance is eligible, at least one permissible base is required for feasibility, and each base supplies one candidate action.

### Feasible policy action

At every admissible state `s`, `\mu(s)` selects a member of `\mathscr X(s)` using the current state. The decision precedes observation of the realized `\omega(s,x)` for the next transition.

### Empty indexed action identity

When `\mathscr R(s)` is empty, `x(s)` has no indexed components and the one-base rule has no instances. There is exactly one family on this empty index set, so `\mathscr X(s)` contains the empty indexed family alone. `\mu(s)` takes that empty action and the system evolves without redeployment.

### State structure

`s_k` is the state just after event `k`. The state `s` contains the clock `\tau`, the event `e`, the ordered ambulance records `A` and the ordered call slots `C`. `\tau(s)` and `e(s)` read the clock and event. The clock is nonnegative, and recorded start and arrival times are consistent with it.

For each `i` from one through `N`, `a_i` records status `\sigma_i`, origin `\ell_i`, destination `d_i` and start time `t_i`. The possible statuses are idle at base, travelling to a call scene, serving at the scene, travelling to hospital, transferring a patient at hospital and returning to base. For a stationary ambulance, origin and destination coincide. `t_i` is the start of the movement for a moving ambulance and the start of the current service phase otherwise.

For each occupied slot `j` from one through `M`, `c_j` records assignment or waiting status `\delta_j`, location `p_j`, arrival time `\zeta_j` and priority `\eta_j`. An assigned call identifies its ambulance consistently with the state. An unused slot has no call attributes or ambulance assignment. A call leaves `C` when the ambulance reaches its scene and starts service. Calls beyond the waiting capacity may be diverted.

### Event-driven stochastic transition

For every event index `k` starting at one, `f` uses `s_k`, `x_k` and the realization of the conditional next-event input to produce `s_{k+1}`. Under policy `\mu`, the same transfer uses `s_k^\mu` and `\mu(s_k^\mu)` to produce `s_{k+1}^\mu`. Events are a call arriving into slot `j`, ambulance `i` departing for that call's scene, arriving at its scene, leaving the scene for hospital, arriving at hospital, finishing at hospital or arriving at base. Decisions occur only at eligible events.

Given the current state and candidate action, `\omega(s,x)` describes the first event in the superposition of the next-call clock and applicable residual travel and service clocks, with the relevant call marks or activity outcome. Over any specified future interval, the probability of no call is the exponential of the negative integrated aggregate arrival rate over that interval. Finite cumulative future arrival intensity can yield a positive probability of no future call. Conditional location at an arrival time with positive total rate has density given by the spatial intensity divided by that rate. At zero total rate this construction supplies no conditional location law. For an activity known to have survived its elapsed time, when survival has positive probability and is the only additional conditioning, the probability of surviving a further interval is the survival probability through the total elapsed and additional time divided by survival through the elapsed time alone. Use the applicable richer conditional law when the state gives further information.

Dispatch serves calls in decreasing priority and first-in-first-out order within each priority, sending the closest available ambulance. If none is available, the call joins the queue subject to capacity. The detailed joint laws, simultaneous-event and dispatch tie handling, queue bookkeeping and in-transit position updates are needed to instantiate the symbolic transition.

### Late urgent call cost

For each transition at index `k`, subject to the horizon cutoff, `c` takes value one precisely when `e(s_{k+1})` records ambulance `i` arriving at the scene of urgent call `j` and the time from that call's arrival `\zeta_j` to `\tau(s_{k+1})` strictly exceeds `\Delta`. Use the reached call's arrival time before its record is removed. A response exactly at the threshold, and every other transition, has cost zero.

### Starting-state horizon cutoff

For every transition starting at `s`, `c` is zero whenever `\tau(s)` is strictly later than `T`. A transition starting at `T` is subject to the usual cost rule. A transition starting at or before `T` may incur the cost even when its successor occurs after `T`.

## Optimality and approximate policy iteration

### Published Bellman equation

At every admissible `s`, `J(s)` is the minimum over `x` in `\mathscr X(s)` of the expected one-transition cost plus discounted continuation value. For a given `x`, `f` and `\omega(s,x)` supply the successor. Include the immediate `c` at full weight and weight `J` at that successor by `\alpha` raised to the elapsed time from `\tau(s)` to the successor clock. Take the expectation of this combined quantity for each candidate before minimizing. At a redeployment event, `\mu^*(s)` is a minimizing action.

### Absolute-to-relative discount identity

For each admissible `s`, when `\alpha` is strictly between zero and one, conditioning on `s_1^\mu` being `s` makes the discount to the absolute start time `\tau(s)` a common positive factor for every cost and every policy. Dividing `J^\mu(s)` by that factor gives the relative-time value of the policy. Its first cost has unit weight, and the continuation is discounted by the elapsed time to the next state. Dividing the minimum of `J^\mu(s)` over policies by the same factor gives `J(s)`. The normalization is restricted to strictly positive discounts.

### Greedy action set with given continuation value

For each evaluated state `s` and each `x` in `\mathscr X(s)`, take the expectation of the immediate `c` plus `\widehat J` at the successor from `f` and `\omega(s,x)`, with only the continuation weighted by `\alpha` raised to the elapsed time to that successor. All actions attaining the smallest expected value belong to the greedy action set. At iteration `n`, use `J` with the coefficients `r^n` as the continuation function `\widehat J`. The sampled comparison below estimates this expectation separately for each action.

### Six-basis value approximation and coefficient domain

At each evaluated state `s`, form `J(s,r)` by multiplying every `\phi_p(s)` by its coefficient `r_p` and adding the products for `p` from one through `P`. `P` is six. Each coefficient can take any real value. All six bases enter the approximation.

### One-event successor samples

At each sampled action comparison, for every `x` in `\mathscr X(s)` and every `h` from one through `H`, apply `f` to `s`, `x` and `\omega_h(s,x)` to generate `s'_h(x)`. Use common random numbers across the candidate actions at a given `h`, while preserving each action's conditional successor law. Each replication samples the residual interarrival time and up to `N` residual travel times and `N` residual service times. It ends at the first next event, including when that event gives no redeployment choice.

### Sampled greedy action selection

At each iteration `n` and each state `s` where the rule is evaluated, compute a score for every `x` in `\mathscr X(s)`. For each `h`, add the transition cost `c` from `s` to `s'_h(x)` under `x` to the continuation value `J` at `s'_h(x)` with `r^n`. Multiply only the continuation by `\alpha` raised to the elapsed time between those states. Average the results over all `H` samples. `\mu^n(s)` selects any action attaining the smallest sample mean. The fourth and sixth bases use the Erlang approximation. The fifth and sixth bases project from the sampled successor. The sample mean is subject to sampling error even with fixed coefficients.

### Coefficient regression

Start at iteration one with `r^1`. Simulate `\mu^n` over the planning horizon in `Q` whole-horizon replications. In each `q` from one through `Q`, retain the states `s_k^n(q)` in event order, with `k` ranging from one through that replication's recorded count `K(q)`. The target `C_k^n(q)` is the sampled discounted cost of starting at that state and continuing under the same policy along the same replication. The target and its feature row are fixed for the fit. The target definition leaves the discount origin and the last included sample unspecified. For strictly positive `\alpha`, absolute-time and elapsed-time totals for the same transitions are related by dividing the absolute-time total by the discount factor raised to the starting state's clock. The cost cutoff still allows a charged horizon-crossing transition.

For each recorded `q` and `k`, take the difference between `C_k^n(q)` and the prediction `J` at `s_k^n(q)` with candidate coefficients `r`, and square it. Add these squared differences over all recorded observations. Select `r^{n+1}` from the minimizers over the six unrestricted real coefficients. Any minimizer suffices if the fit is rank deficient. Increase `n` by one and repeat from policy improvement. This procedure uses a fitted continuation value and a sampled action comparison.

## Feature definitions

### Constant basis

For every evaluated state `s`, `\phi_1(s)` has value one. It supplies the intercept.

### Unreachable-call indicator count by slot

For each slot `j` from one through `M`, `G_j(s)` counts ambulances among the `N` fleet records whose `\sigma_i` indicates they are travelling to that slot's call scene and whose estimated response time is at least `\Delta`. Estimate the response time by adding the deterministic travel time `d` from `\ell_i` to `d_i` to the movement start `t_i`, then subtracting the call arrival time `\zeta_j`. The indicator `1(\cdot)` contributes one when its test holds and zero otherwise. Equality at the threshold qualifies, and all priorities are included. An unused slot has no matching ambulance and contributes zero without evaluating a missing arrival time.

### Unreachable-call basis

For every evaluated state `s`, `\phi_2(s)` adds `G_j(s)` over all slots `j` from one through `M`. It aggregates the count of en-route assignments that meet the feature's delay test.

### Subregional rate construction

For each `l` from one through `L` and each nonnegative `t`, obtain `\Lambda_l(t)` by integrating `\Lambda(t,x,y)` over the spatial subregion `R_l` at that time. These unscaled rates govern the underlying arrival process and supply the feature weights and the projected clock.

### Dispatch availability and current location

At each evaluated `s`, test `\sigma_i` for each `i` from one through `N`. Include `i` in `\mathscr A(s)` exactly when the ambulance is idle at base or returning to base. `\widehat\ell_i(s)` is its actual location at `\tau(s)`, with in-transit positions supplied by the applicable dynamics. This set serves dispatch and coverage evaluation. Redeployment eligibility follows the hospital-completion event rule.

### Coverage count

For each `l` from one through `L`, `N_l(s)` counts members `i` of `\mathscr A(s)` for which the deterministic travel time `d` from `\widehat\ell_i(s)` to `\rho_l` is at most `\Delta`. Equality qualifies.

### Coverage server set

For each `l` from one through `L`, `\mathscr N_l(s)` contains precisely the ambulances `i` in `\mathscr A(s)` whose deterministic travel time from `\widehat\ell_i(s)` to `\rho_l` is at most `\Delta`. Its cardinality is `N_l(s)` and ranges from zero through `N`.

### Current uncovered-rate basis

For every evaluated `s`, `\phi_3(s)` adds the unscaled rates `\Lambda_l(t)` at `\tau(s)` over the subregions `l` whose `N_l(s)` is zero. Covered subregions contribute zero.

### Scaled effective Erlang arrival rate

For each `l` from one through `L`, construct `\lambda_l(s)` by considering each `i` in `\mathscr N_l(s)` and, for that ambulance, each subregion `k` from one through `L`. If deterministic travel from `\widehat\ell_i(s)` to `\rho_k` takes at most `\Delta`, add that subregion's rate `\Lambda_k(t)` at `\tau(s)` multiplied by `\kappa`. Otherwise the pair contributes zero. A subregion's rate contributes once for each qualifying ambulance. An empty server set gives a zero effective rate. The total must be finite and nonnegative. This scaled construction is the operative version of the effective arrival-rate rule. `\kappa` acts only on these terms. The underlying arrival process, the external feature weights and the projected clock use the unscaled rates.

### Erlang loss function

For each evaluation of `\mathscr L(\lambda,\mu,n)`, `\lambda` is a nonnegative arrival rate, `\mu` is a strictly positive per-server service rate and `n` is a nonnegative integer server count. Form the offered load by dividing `\lambda` by `\mu`. The numerator is the offered load raised to the server count, divided by the factorial of that count. The denominator adds the corresponding terms for every integer `k` from zero through `n`, using `k` as both the power and the factorial index. The term of degree zero is the constant one. Divide the numerator by the denominator. With zero servers the result is one, including at zero arrival rate. With a positive server count and zero arrival rate the result is zero.

### Author approximation to busy-coverage probability

For each `l` from one through `L`, `P_l(s)` represents the probability that all ambulances able to reach a call in the subregion on time are busy. For feature evaluation, use the value of `\mathscr L` with arrival rate `\lambda_l(s)`, service rate `\mu_l(t)` at `\tau(s)` and server count given by the cardinality of `\mathscr N_l(s)`. The result is a probability between zero and one inclusive. The loss model approximates this probability inside the features. The service rate `\mu_l(t)` is distinct from the policy `\mu`, and the EMS transition retains its queue and fixed dispatch rules.

### Current missed-rate basis

For every evaluated `s`, `\phi_4(s)` adds the contributions of all subregions `l` from one through `L`. Each contribution is the unscaled arrival rate `\Lambda_l(t)` at `\tau(s)` multiplied by the Erlang approximation used for `P_l(s)`.

### Projected snapshot

For every argument `s` of the fifth or sixth basis, construct `\vec s(s)` as follows. Add the unscaled rates of all `L` subregions at `\tau(s)`. The projection is defined when this total is positive. Advance the clock by the reciprocal of that total. At a zero total there is no specified projected clock. Apply this domain condition wherever the features are evaluated, including sampled successors and regression states. The clock advance is a heuristic lookahead.

Keep `e` and `C` unchanged. Form `\vec A` from the projected records `\vec a_i` for all `i` from one through `N`. Move each moving ambulance to its destination `d_i` and give it the status `\vec\sigma_i` it has upon reaching that destination. Keep stationary ambulances in place with their existing status. Set both location entries of each `\vec a_i` to `d_i` and its time entry to the projected clock. The projected snapshot is used within the features. The next-event dynamics continue to use `f`.

### Future uncovered-rate basis

For every evaluated `s`, `\phi_5(s)` applies the coverage count `N_l` at `\vec s(s)` for every `l` from one through `L`. Reevaluate availability and travel-time coverage in that snapshot. Add the unscaled arrival rates at the projected clock only for subregions with a projected coverage count of zero.

### Future missed-rate basis

For every evaluated `s`, `\phi_6(s)` uses `\vec s(s)` to recompute the server sets, scaled effective arrival rates and Erlang probabilities for every `l` from one through `L`. Use the service rates at the projected clock. Multiply each resulting `P_l` by the matching unscaled arrival rate at that clock and add the products.

## Experimental reference inputs

The city experiments used a 14-day `T`, a discount factor `\alpha` of 0.8, all-zero `r^1`, `Q` of 30 and `H` from 10 to 25. The preliminary search for `\kappa` covered zero through three, with reported values of 0.1 for Edmonton and 1.6 for the second city. Edmonton used an eight-minute `\Delta`. These values apply to the experiments. The reported undiscounted missed-call percentage is a performance statistic.
