# Infinite-horizon dynamic bus substitution policy

## Service setting

A transit agency operates a bidirectional loop with two diametrically opposite termini. The model follows services in one direction. A bus delayed by traffic can face a larger gap to its predecessor. More passengers accumulate in that gap, and the extra boarding time can delay the bus further. The agency can intervene by sending a standby bus to the scheduled position of an early or late service.

At execution, the two vehicles exchange indices. The incoming bus takes over the service at its scheduled position. Passengers already aboard the outgoing vehicle stay on it until their destinations. That vehicle closes boarding and continues along the route to discharge them. A dispatch decision therefore affects current passenger costs, the time at which a vehicle becomes available again, and its location for a subsequent dispatch.

## Sets, indices, and time

- `\mathcal N` is the set of operating services. The index `n` runs from one through `N`, a positive integer. The service immediately ahead of `n` is its predecessor. The predecessor of the first service is the last service, so index zero refers to `N`. The indices maintain cyclic order and may be exchanged if two buses pass.
- `\mathcal M` is the standby fleet. The index `m` runs from one through `M`, a finite nonnegative integer. It identifies either a standby bus or the outgoing vehicle followed during retirement. Both fleet sizes are fixed within an instance. A zero standby fleet gives empty assignment sums.
- `t` indexes unit system steps starting at zero and continuing indefinitely. Operationally, successive decisions are `\Delta` steps apart, and an assignment executes `\Delta` steps after its decision. The objective and the decision rows (21) through (29) are indexed by **every** nonnegative integer `t` as written.
- `t'` indexes the unit steps of a particular retirement, starting at the execution of its assignment. In the retirement-cost integral, `t'` serves as a continuous integration variable.
- `\Omega` is the full Bellman state space. In order, its four blocks are all real vectors of length `N`, all real vectors of length `N`, all real vectors of length `M`, and all real vectors of length `M`. Physical occupancies and residual times are nonnegative. The Bellman relation is stated on the entire ambient space.

## Parameters and scheduled quantities

- `L` is the positive loop length. An arbitrary origin defines route coordinates. If the origin is a terminus, the other terminus lies half a loop away. Half the loop length is also the maximum passenger trip distance. `E` is the common positive cruising speed. Speeds are expressed as distance per unit system step.
- `\Delta` is a positive integer number of steps. It must cover the longest required standby insertion trip at speed `E`. The function `\delta(y_1,y_2)` gives the length of the shorter of the two route arcs between the physical locations of its arguments. It accepts unwrapped coordinates, so adding whole laps to either argument leaves the distance unchanged. Half a loop at cruising speed is a sufficient lead time for arbitrary locations. For a specified collection of trips, the requirement uses their actual longest travel time.
- `\lambda` is the nonnegative passenger arrival rate per unit distance and time, uniform along the route and constant over time. `A` and `B` are the nonnegative service times per alighting and boarding passenger, respectively. Operating buses handle boarding and alighting simultaneously. Boarding determines dwell time when passengers board.
- `\sigma` is the nonnegative standard deviation of a one-step operating displacement. Each `\widetilde\omega_n(t)` is an additive Gaussian displacement with zero mean and variance given by the square of `\sigma`. The increments are independent across services and steps. A zero standard deviation gives a zero increment with certainty.
- `\mu` is the nonnegative monetary value of one unit of passenger time. `c_M` is the nonnegative incremental vehicle operating cost per unit of deadheading or retirement time. Drivers receive wages regardless of dispatch, so this rate excludes those wages. Rates use consistent distance, unit-step time, and monetary units.
- `S` is the homogeneous scheduled spacing, obtained by dividing `L` by `N`. To obtain the scheduled commercial speed `V`, multiply `\lambda`, `B`, and `S`, subtract the result from one, and scale `E` by the resulting factor. For each service, initialize its unwrapped scheduled position `Y_n(t)` at time zero by multiplying `S` by the number of service indices greater than `n`. Advance that position by `V` at every unit step.
- `f` is the scheduled fraction of passengers alighting in one step. With the passenger’s current location as origin, the remaining destination distance has a triangular density that peaks at zero and falls linearly to zero at half a loop. Divide `V` by half the loop length and multiply that ratio by the difference between two and the same ratio. This gives `f`. The scheduled load `\bar O_n(t)` approximately advances by retaining the share of the current load left after this fraction alights and adding the boardings given by `\lambda` times `S`. Under the stated convergence condition that the retained share is less than one, the equilibrium load `O_{\mathrm{eq}}` is the scheduled boardings per step divided by `f`. This quotient requires a nonzero `f`. The equilibrium is needed when a scheduled equilibrium load is requested or used for initialization.

## Decisions and state

`z_{m,n}(t)` is the independent dispatch decision for standby index `m` and service `n`. A one orders the exchange for execution after the lead interval. A zero leaves that pair unused. The agency may leave every pair unused. `\mathbf z` collects these decisions. The auxiliary binary variable `u_m(t)` records availability for the assignment test. Decisions use the observed state at `t`. The subsequent operating disturbances, and hence the outgoing loads at execution, are still unknown at that decision.

At the start of a stage, `\boldsymbol\epsilon` contains the operating schedule deviations, `\mathbf O` the operating occupancies, `\boldsymbol\tau^R` the standby residual times before reassignment, and `\mathbf y^R` the unwrapped standby positions. A specified starting-state evaluation supplies these four blocks together in fleet-index order at stage-local time zero. Subtracting each initial deviation from its scheduled position recovers the operating position. Subsequent states, trajectories, speeds, occupancies, costs, and the value function `J` are determined within the control problem.

## Objective (20)

Minimize undiscounted total cost over the infinite horizon. For each nonnegative integer `t` and each service `n` in `\mathcal N`, integrate the operating passenger cost rate `C_n^{\mathrm{pax}}(t)` from that time until `\Delta` steps later and take the expectation of the integral. Add the substitution charge `C_{m,n}^R(t)` for every `m` in `\mathcal M` outside that operating-cost expectation. Sum the resulting contributions over services and time. The substitution charge has its own expectation in (18). The objective uses total cost without average-cost normalization and reuses `t` as the integration variable. The unit-step dynamics do not specify how to evaluate every cost operand between grid points.

## Route and operating dynamics

### Forward cyclic spacing (1)

For every service `n` in `\mathcal N` and every unit step `t`, obtain `s_n(t)` by subtracting the service’s route coordinate `x_n(t)` from its predecessor’s route coordinate. If the difference is negative, add `L` once. Otherwise use the difference directly. This measures the forward gap on the loop. Coincident coordinates give zero, including across the index wraparound.

### Route coordinate (2)

For every `n` in `\mathcal N` and every `t`, map the unwrapped position `y_n(t)` to `x_n(t)`. Divide the unwrapped position by `L`, round that quotient down to an integer, and subtract that many loop lengths from the unwrapped position. The result lies between zero inclusive and `L` exclusive, including for a negative unwrapped position.

### Operating commercial speed (6)

For every `n` in `\mathcal N` and every `t`, approximate the instantaneous commercial speed `v_n(t)` by scaling `E`. The scale factor is the share left of one after subtracting the product of `\lambda`, `B`, and `s_n(t)`. This step approximation holds spacing-generated demand constant during the step and distributes dwell time continuously along the route.

### Operating motion (7)

For every `n` in `\mathcal N` and each unit step `t` between exchanges, advance `y_n(t)` by the distance covered at `v_n(t)` in one step and add `\widetilde\omega_n(t)`. This gives the next unwrapped operating position and transmits the operating uncertainty to the execution state.

### Operating deviation (8)

For every `n` in `\mathcal N` and every `t`, subtract actual unwrapped position `y_n(t)` from scheduled position `Y_n(t)` to obtain `\epsilon_n(t)`. The deviation is a distance. A positive value indicates late service and a negative value indicates early service. At exchange, (21) uses the position reached by the outgoing vehicle to determine the deviation carried by the service afterward.

### Operating occupancy (9)

For every operating `n` in `\mathcal N` and each unit step `t`, divide `v_n(t)` by half of `L`. Multiply the ratio by two minus the same ratio to obtain the approximate alighting fraction. Apply the remaining fraction to the current occupancy `O_n(t)` and take the greater of the resulting load and zero. Then add the boardings given by `\lambda` times `s_n(t)` to obtain the approximate next occupancy. The lower bound applies to retained load before boardings are added.

## Exchange and retirement

### Outgoing position at exchange

For each `m` in `\mathcal M`, `n` in `\mathcal N`, and decision time `t` at which `z_{m,n}(t)` is one, initialize `y_m^R(t+\Delta)` at `y_n(t+\Delta)`, the outgoing vehicle’s unwrapped position immediately before exchange. This is the starting point of its retirement trajectory.

### Outgoing load at exchange

For each `m` in `\mathcal M`, `n` in `\mathcal N`, and decision time `t` at which `z_{m,n}(t)` is one, initialize `O_m^R(t+\Delta)` with the outgoing occupancy `O_n(t+\Delta)`. These riders finish their trips aboard the outgoing vehicle. A physically empty standby arrives empty before service boardings. Rows (21) through (23) give no separate entering-service occupancy reset, and the observation time of the next operating load relative to boarding is unspecified.

### Retirement motion (10)

For each retiring `m` and each retirement step `t'` starting at execution, advance `y_m^R(t')` by the one-step distance at retirement speed `v_m^R(t')`. This unwrapped trajectory has no added displacement disturbance.

### Retirement commercial speed (11)

For each retiring `m` and each retirement step `t'`, determine the remaining distance allowance by subtracting the distance traveled since `y_m^R(t+\Delta)` from half of `L`, using `y_m^R(t')` as the current position. For positive `O_m^R(t')`, divide `A` by this remaining distance. Multiply the result by the current occupancy and by the difference between two and the reciprocal of the remaining distance. Take the greater of the resulting service time per unit distance and zero, add the reciprocal of `E`, and invert the total to approximate `v_m^R(t')`. The positive-load branch requires nonzero remaining distance. When the load is zero or lower, the specified speed is zero. An empty bus stops.

### Retirement occupancy (12)

For each retiring `m` and each retirement step `t'`, divide `v_m^R(t')` by the remaining distance defined from `L`, `y_m^R(t+\Delta)`, and `y_m^R(t')` in (11). Multiply this ratio by two minus the same ratio to obtain the alighting fraction. Apply the complementary fraction to `O_m^R(t')` and take the greater of the resulting load and zero as the approximate next occupancy. Boarding is closed throughout retirement.

At exactly half a loop traveled, the individual ratios are undefined. Along a physical path generated by the defined steps, the retained load scales with the square of the remaining distance. A first exact hit of the endpoint therefore gives an empty vehicle. Its speed and subsequent load are zero, as is its aggregate alighting contribution when the delay factor is defined. The step law supplies no clipping rule for a step that crosses the endpoint.

### Retirement deviation (13)

For every pair `m` and `n` that exchanged indices, and every retirement step `t'` starting at execution, subtract `y_m^R(t')` from `Y_n(t')` to obtain `\epsilon_{m,n}^{R}(t')`. This measures the outgoing vehicle’s signed deviation against the schedule of the service it relinquished.

### Full retirement duration (14)

For every `m` entering retirement, compute `\tau_m(t+\Delta)` by adding the cruising time for half of `L` at speed `E` to the time for all passengers in `O_m^R(t+\Delta)` to alight at `A` time units each. This conservative duration uses the full half-loop distance. It is real-valued without step rounding and is random at decision time because the execution-time load is random.

### Residual time initialization (15)

For each `m` entering retirement, initialize `\tau_m^R(t+\Delta)` to its full duration `\tau_m(t+\Delta)`. This starts the reassignment clock for the outgoing vehicle.

### Unit-step residual countdown (15)

For every `m` in that retirement and every step `t'` starting at execution, subtract one time unit from `\tau_m^R(t')` and take the greater of the result and zero as the next residual time. A fractional residual can thus reach zero on the next step.

### Availability on the retirement path (16)

For every `m` in that retirement and each step `t'` starting at execution, set `u_m(t')` to one when `\tau_m^R(t')` is zero and to zero when the residual is positive. These cases specify readiness on the physical retirement path.

## Cost definitions

### Operating passenger cost rate (17)

For every `n` in `\mathcal N` and every cost time `t`, calculate `C_n^{\mathrm{pax}}(t)` from alighting delay and waiting. Divide `\epsilon_n(t)` by `V` and take the positive part to obtain the chargeable delay per alighting passenger. Divide `v_n(t)` by half of `L`, multiply the ratio by two minus that ratio, and apply the resulting fraction to `O_n(t)`. Multiply the resulting alightings by the chargeable delay. For waiting, divide `s_n(t)` by `v_n(t)` to obtain the headway. Apply half that headway to the boardings given by `\lambda` times `s_n(t)`. Add the two passenger-time contributions and multiply their total by `\mu`. Both `V` and `v_n(t)` must be nonzero for these divisions.

### Substitution cost (18)

For every `m` in `\mathcal M`, `n` in `\mathcal N`, and decision time `t`, compute `C_{m,n}^R(t)` for the candidate exchange. Apply `\delta(y_1,y_2)` from `y_m^R(t)` to the scheduled insertion position `Y_n(t+\Delta)`, divide the distance by `E`, and charge `c_M` for each unit of that deadheading time. Add the expectation of two retirement costs taken together. The first charges `c_M` for the full duration `\tau_m(t+\Delta)` of the selected outgoing vehicle. The second integrates `C_{m,n}^{\mathrm{pax}}(t)` from execution until that duration has elapsed. The integral is taken in `t'`, while its written rate argument is `t` throughout. Where defined, this integral gives the rate at `t` multiplied by the retirement duration. The deadheading charge is outside the expectation. Multiply the entire charge by `z_{m,n}(t)` so that only the chosen pair incurs it.

### Retiring passenger cost rate (19)

For every `m` in `\mathcal M`, `n` in `\mathcal N`, and cost time `t` for the corresponding retirement, divide `\epsilon_{m,n}^R(t)` by `V` and take its positive part. Construct the distance denominator by starting with half of `L`, adding `\epsilon_{m,n}^R(t)`, subtracting `Y_n(t)`, and adding `y_m^R(t+\Delta)`. By (13) this is the remaining distance allowance. Divide `v_m^R(t)` by that denominator and multiply the ratio by two minus the same ratio. Apply the resulting fraction to `O_m^R(t)`, multiply by the positive delay per alighting passenger, and value that passenger time at `\mu` to obtain `C_{m,n}^{\mathrm{pax}}(t)`. Boarding is closed, so the rate charges alighting delay alone. The displayed divisions require nonzero `V` and a nonzero distance denominator, subject to the physical aggregate endpoint result described under (12).

## Execution and assignment constraints

Each of the following decision rows applies at every nonnegative integer `t` in the formulation. Execution is `\Delta` steps later.

### Service deviation at execution (21)

For each `n` in `\mathcal N`, inspect `z_{m,n}(t)` across all `m` in `\mathcal M`. If no standby is assigned, `\epsilon_n(t+\Delta)` is `Y_n(t+\Delta)` less the outgoing pre-exchange position `y_n(t+\Delta)`. If a standby is assigned, the incoming vehicle takes the scheduled position and the post-exchange service deviation is zero.

### Standby residual time at execution (22)

For each `m` in `\mathcal M`, use `z_{m,n}(t)` across all `n` in `\mathcal N` to determine `\tau_m^R(t+\Delta)`. An unassigned standby index carries forward `\tau_m^R(t)` reduced by `\Delta`, with a lower limit of zero. An assigned index takes the full duration `\tau_m(t+\Delta)` calculated from the selected outgoing vehicle’s execution-time load.

### Standby position at execution (23)

For each `m` in `\mathcal M`, every service `n` in `\mathcal N` contributes its pre-exchange `y_n(t+\Delta)` weighted by `z_{m,n}(t)` to `y_m^R(t+\Delta)`. An assigned index takes the selected outgoing position. For every unassigned index the sum gives position zero, including for an idle vehicle. Subsequent deadheading costs use this position update. The operational description also allows an empty vehicle to stay where it emptied or park nearby.

### One substitution per service (24)

For each `n` in `\mathcal N`, the number of assignments selected by `z_{m,n}(t)` across all `m` in `\mathcal M` may be at most one. This lets one standby take over a service and also permits the service to continue without an exchange.

### One assignment per available standby bus (25)

For each `m` in `\mathcal M`, the number of assignments selected by `z_{m,n}(t)` across all `n` in `\mathcal N` may be at most `u_m(t)`. An available bus can take at most one service. An unavailable bus receives no assignment.

### Strict residual-time test (26)

For each `m` in `\mathcal M`, `\tau_m^R(t)` must be strictly greater than the negative of `u_m(t)`. Thus an indicator of zero requires a strictly positive residual, however small. An indicator of one requires a residual strictly greater than negative one. No positive tolerance is specified for this strict test.

### Availability upper test (27)

For each `m` in `\mathcal M`, the upper bound on `\tau_m^R(t)` is its current value increased by `\Delta`, then multiplied by one minus `u_m(t)`. An indicator of one requires a nonpositive residual, hence zero on a physical state. An indicator of zero leaves the upper bound at the current residual plus the decision interval. Together with (26) and (28), this tests readiness at decision time `t`. The operational description calls the indicator availability at execution. A positive current residual that expires during the lead interval still makes the bus ineligible for this decision.

### Availability domain (28)

For every `m` in `\mathcal M`, `u_m(t)` must be either zero or one. Its two values encode unavailable and available status for the assignment and residual-time tests.

### Assignment domain (29)

For every `m` in `\mathcal M` and `n` in `\mathcal N`, `z_{m,n}(t)` must be either zero or one. Each pair is therefore either unused or selected for a complete service takeover at execution.

## Value of the full-state policy

### Full-state Bellman representation (30)

For every state in `\Omega`, `J` gives the minimum, over feasible binary actions `\mathbf z`, of the current stage cost plus the expected value of the next state. Read the current state arguments in the order `\boldsymbol\epsilon`, `\mathbf O`, `\boldsymbol\tau^R`, `\mathbf y^R`. The action array is written with `N` rows and `M` columns, and the pair decisions are denoted by `z_{m,n}(t)` with the standby index first.

For a stage beginning at local time zero, sum over `n` in `\mathcal N` the expected integral of `C_n^{\mathrm{pax}}(t)` from zero through `\Delta` and the substitution charges for all `m` in `\mathcal M`. The stage expression uses `C_{m,n}^R(\Delta)`, whereas (18) and (20) index the charge by decision time. Add one expectation of `J` over the joint transitioned blocks `\boldsymbol\epsilon'`, `\mathbf O'`, `\boldsymbol\tau^{R\prime}`, and `\mathbf y^{R\prime}` in `\Omega`. Their distribution follows from the action and the operating disturbances. This continuation value accounts for the effect of dispatch on later service, loads, readiness, and positions.

The full policy ranges over infinitely many times and a continuum of states. The physical step approximations in (6), (9), (11), and (12) have no specified tolerance bands. The model supplies neither a general speed floor nor a common convention resolving its integration-time and stage-index differences. A finite upper bound on undiscounted total cost and an exact finite Gurobi formulation of the full policy are unestablished.

## The ten published instances

The printed objective (20) sums undiscounted costs over infinitely many steps. Equation (18) contains a time-index discrepancy in the retirement integral, and (19) does not itself impose the nonnegative physical convention used in the experiment. With that convention, positive demand and distinct bus positions, each step has a positive lower bound on waiting cost, so the sum diverges. Each registered case therefore evaluates a feasible bus-substitution feedback policy over four hours. Report the held-out mean dispatch-related cost and its 95% sampling interval as statistics of that policy. The finite state-grid objective is reported separately.

The published physical experiment has two operating buses and one standby. The feedback policy is fitted before the evaluation paths are examined. Its confidence interval quantifies sampling uncertainty in the four-hour mean. It does not bound the best policy over all dispatch strategies.
