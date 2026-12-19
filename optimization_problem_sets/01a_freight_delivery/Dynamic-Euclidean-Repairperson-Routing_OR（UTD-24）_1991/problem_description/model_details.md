# Single-vehicle dynamic traveling repairman problem

## Scenario

A dispatcher operates one mobile repair vehicle in a planar service region. Requests arrive throughout an unbounded operating horizon. Each request has a location and requires on-site service. The dispatcher chooses which outstanding request to serve as information becomes available. Performance is measured from each request’s arrival through completion of its on-site service, including all time spent waiting.

## Sets and indices

- `\mathscr{A}` is the instance-supplied service region, a bounded, convex subset of the Euclidean plane `\mathbb{R}^2` with strictly positive, finite area. Both polygonal and nonpolygonal regions are admissible.
- `i` indexes demands in arrival order, starting at one and continuing indefinitely. The policy may serve demands in a different order.

## Parameters and stochastic inputs

- `A` is the planar area of `\mathscr{A}`, determined by the planar Lebesgue measure of the supplied region. Demand locations are independent and uniformly distributed on `\mathscr{A}`. For any planar measurable set `B`, the probability that a demand falls in `B` is the area common to `B` and `\mathscr{A}` divided by `A`.
- `\lambda` is the finite, strictly positive rate of the Poisson arrival process, measured in arrivals per unit time. At zero rate the process produces no demands, so the objective indexed by successive arrivals is undefined in that case.
- `\text{law of }s_i` is the instance-supplied common probability law for the nonnegative on-site service durations. `s_i` is the duration for demand `i`. The durations are independent across demands and identically distributed. The common law may have finite or infinite support.
- `\bar{s}` is the strictly positive mean of `s_i`, obtained by averaging the duration under its common law. `\overline{s^2}` is the second raw moment, obtained by squaring the duration before averaging under the same law.
- `\rho` is the fraction of time the vehicle spends performing on-site service, with values from zero through one. For a stable system, `\rho` is obtained by multiplying `\lambda` by `\bar{s}`. This identity is supplied only for the stable-system case.

## Decision variable

`\text{service policy}` is the sole decision object. Its domain is the full space of admissible real-time policies. For each history at which a routing decision occurs, the policy governs which outstanding demand the vehicle serves. Histories can include continuously varying observed times and locations and can extend over the unbounded operating horizon. The policy may also specify where the vehicle waits when idle.

## Objective

For each arrival index `i`, `T_i` is the elapsed time from the arrival of demand `i` until its on-site service is complete. For a given `\text{service policy}`, take the expectation of `T_i` under the stochastic inputs and that policy for each arrival index, then take the limit of those expectations as `i` tends to infinity in arrival order. This limit defines the steady-state system time `T`. Choose an admissible `\text{service policy}` to minimize `T`. `T^*` denotes the optimal system time.

## Policy-induced quantities

- For each demand `i`, its waiting time `W_i` is `T_i` with its own on-site service duration `s_i` subtracted. The steady-state waiting time `W` is `T` with the mean on-site service duration `\bar{s}` subtracted.
- For each served demand `i` with a predecessor in service order, `d_i` is the travel time from that predecessor’s location to the location of demand `i`. The travel time `d_i` and on-site duration `s_i` are the two components of its total service requirement. Travel times are generally dependent.
- `\bar{d}` is the limit of the expected `d_i` as `i` tends to infinity in arrival order. The model assumes this limit exists.

## Constraints

### Real-time routing information

At each routing decision and for every information history available then, `\text{service policy}` may use only current and past information available to the dispatcher. The choice of which demand to serve is among outstanding demands. The policy knows future demands through their stochastic description and can use realized demand information only as it becomes available through the real-time process.

### Single vehicle at unit speed

Throughout every trip between demand locations in `\mathscr{A}`, the single vehicle travels at a constant speed of one distance unit per unit of travel time. This fixed speed governs the travel time `d_i` for each demand `i` with a predecessor in service order.

### Nonpreemptive on-site service

For every demand `i` whose on-site service has begun, the vehicle must continue that service without interruption for its duration `s_i`, through completion. The policy must wait for completion before switching to another demand.
