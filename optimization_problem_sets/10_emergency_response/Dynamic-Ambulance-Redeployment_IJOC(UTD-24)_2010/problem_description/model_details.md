# Ambulance redeployment after hospital handoff

## Scenario and decision maker

Choose a base for an ambulance immediately after its hospital handoff. Only the current post-event state and the laws of future events are available.

## Sets and indices

- `\mathscr B` is the finite set of permissible bases, including any other approved parking and rest locations. `b` identifies a base. `i` indexes the fleet from one through `N`, and `j` indexes the call slots from one through `M`.
- The call region is $R$. Event index $k$ starts at one.

## Parameters and input data

- $N$ is the fleet size and $M$ is the waiting capacity.
- `T` is the finite nonnegative end of the planning interval, which starts at zero. The initial post-event state `s` is given. `\alpha` is a fixed discount factor from zero inclusive to one exclusive. If `\alpha` and the applicable time exponent are both zero, the discount evaluation requires a convention left unspecified. `\Delta` is a fixed finite response-time threshold in the common time units.
- The space-time Poisson call intensity is $\Lambda(t,x,y)$. Call marks specify priority and urgency.
- Travel, scene service and hospital transfer times follow the specified conditional laws.
- If transport to hospital is possible, provide the applicable hospital-selection law. Provide the hospital locations used by that law or by hospital-related states. When the instance allows a no-transport outcome, supply its transport law and the applicable natural state update. The specification leaves the detailed update after a no-transport scene completion open. Conditional outcome probabilities are nonnegative and sum to one in each applicable case. Zero-probability outcomes are permitted. The laws retain any specified dependence, including dependence on call time or location.

## Decision variables

The state-feedback policy `\mu` chooses the action family `x(s)` at each admissible event state `s`. Its binary components `x_{ib}(s)` indicate whether eligible ambulance `i` is sent to base `b`. In a local comparison, `x` denotes one candidate action family. In a trajectory, `x_k` denotes the action at event `k`. These are representations of the same decisions. The policy is defined over an event-state domain with continuous quantities such as time.

## Objective

Minimize $J^\mu(s)$, the expected sum of late urgent call indicators conditional on the initial state $s$. Each transition has weight $\alpha^{\tau(s_k^\mu)}$ at its starting time.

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

## Decisions and evaluation by instance

The small, medium and large instances specify finite event histories and a discrete clock. A policy assigns a permissible base at each reachable redeployment decision using only the state available at that time. The objective uses the event probabilities and discount weights in the instance.

For the empirical instance, specify the base for each entry in the policy table. In every complete block of eight consecutive entries, the middle choice of any three adjacent entries must match at least one of its neighbors. The score averages the costs over the prescribed scenarios.

## Published instances

The finite event model uses `queue_capacity` for waiting calls. It equals 1 in each of the three released instances. The values 4, 6 and 8 in `source_queue_capacity` describe the source configurations. The evaluated action table, transition probabilities and discounted cost refer to the published event process.

Set the first base label and the input’s `initial_pending_return_tick` in `witness`. Cover every reachable pending decision once in `policy` with rows `[tick, hospital, remaining, base]`. Ticks start at `start_tick - 1`. Hospital and base indices start at zero. Sort the other vehicles’ phase codes in ascending order. The reachability table numbers bases, returns by hospital then base, scene and subsequent service states in order. Alternatively give objects with `hospital`, `remaining`, and `intervals` of the form `[first tick, last tick, base label]`, inclusive. The checker computes the fixed-policy discounted cost interval. A reported objective is optional.
