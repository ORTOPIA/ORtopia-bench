# Fleet dispatch and repositioning

The small and medium instances use the multi-period model below. The large instance uses the single-period model in the last section.

## Small and medium instances with one vehicle type

## Scenario and model scope

A transportation operator manages a fixed fleet of one vehicle type across a network of locations. In each period, the operator observes available vehicles and current freight loads, then chooses loaded movements and empty repositioning movements. Travel between every ordered pair of locations takes one period. Movements from a location to itself are included.

Loads not covered in their arrival period are handled by an emergency subcontractor and immediately leave the system. They are not carried forward as backlog. Future load realizations are unavailable when current dispatch decisions are made. Cost minimization expresses the intended profit-oriented management of the fleet; loaded movements can have negative costs reflecting their economic contribution.

The selected model is the complete sequence of supplied-policy stage problems (11)–(17), operated through trajectory recursion (18). The policy `\pi` is fixed. Each stage minimizes immediate dispatch cost plus a supplied continuation approximation. This is neither policy training nor a joint, perfect-information optimization of the entire horizon. The continuation embedding is exact for the supplied approximation, not a claim that the approximation equals the true expected future cost.

## Sets and indices

- `\mathcal T`: Dispatch periods, numbered from one through `T`. The index `t` identifies the current period, and stage problems are solved in increasing time order.
- `\mathcal I`: A finite, nonempty set of locations. The indices `i` and `j` denote origin and destination, respectively. Every ordered origin–destination pair is included, including pairs with the same origin and destination.
- `\mathcal K`: The vehicle-type set, containing exactly one type. Vehicle-type superscripts are therefore omitted from all data and variables.
- `\mathcal L`: Movement modes, numbered from zero through `L`. The index `l` selects a mode. Mode zero denotes empty repositioning; modes one through `L` denote different loaded movements.
- `q`: Unit continuation-segment index, running from one through `R`. Each segment covers the unit interval between the integer immediately preceding `q` and `q`. There are no segments when `R` is zero.
- `\mathcal Y(r_t,d_t)`: The physical feasible set of dispatch vectors and the next-period states they generate. Its membership rules are origin vehicle balance, next-state arrival balance, observed load availability, and nonnegative integer dispatch counts. It is defined by these rules rather than supplied or enumerated independently.

## Parameters and supplied information

### Horizon, fleet, and states

- `T`: Positive integer number of dispatch periods.
- `L`: Nonnegative integer number of loaded movement modes. Empty repositioning is included in addition to these modes.
- `R`: Nonnegative integer total fleet size and number of unit continuation segments per location. It is distinct from the state-transition function `R_{t+1}^\pi`.
- `r_1`: Initial vehicle-state vector, with one nonnegative integer component per location. Its components total `R`.
- `r_{it}`: Vehicles available at location `i` in the current period `t`.
- `r_t`: Current-state vector containing `r_{it}` over `\mathcal I`. It is fixed within the current stage. Initially it is supplied by `r_1`; subsequently it is copied from the preceding stage's solved next-state vector. It is not an independently prescribed horizon-wide state schedule.

### Dispatch costs and observed loads

- `c_{ijlt}`: Cost per vehicle dispatched from `i` to `j`, in mode `l`, during `t`. It is specified for every pair of locations, every movement mode, and every period. Finite coefficients have no universal sign restriction. Loaded-movement costs are often negative, but negativity is not required.
- `c_t`: Vector of all current-period dispatch-cost coefficients.
- `D_{ijlt}`: Random load availability for the corresponding origin, destination, mode, and period.
- `D_t`: Vector of current-period random load availabilities.
- `d_{ijlt}`: Observed realization of the corresponding load availability. Loaded-mode observations are nonnegative integers.
- `d_t`: Vector of observations in the current period.
- `d`: Realized load trajectory containing the observations for all periods. Although a complete trajectory may be supplied for evaluation, only `d_t` may enter the current stage problem.

Empty repositioning has unlimited load availability: `D_{ij0t}` and its observed counterpart `d_{ij0t}` are positive infinity for every origin, destination, and period. This does not create unlimited vehicles; vehicle balances still restrict dispatches.

An incompatible loaded mode is represented by positive-infinity `c_{ijlt}` coefficients for that entire mode across all origins, destinations, and periods. Empty-mode costs remain finite. This convention is not permission to invent lane-specific incompatibility restrictions, substitute large finite penalties, remove variables, or add zero-dispatch constraints. Infinite objective coefficients require an explicitly justified extended-cost interpretation; evaluation of zero dispatch against an infinite coefficient is not otherwise specified. Instances with all dispatch costs finite avoid this unresolved arithmetic issue while retaining every model constraint.

The stochastic assumption is that, conditional on `r_t`, the current random load vector `D_t` is independent of past load vectors. Neither within-period independence nor a particular probability distribution is imposed. A realized trajectory alone does not specify a probability law.

### Fixed policy and continuation coefficients

- `\pi`: Supplied policy, represented by its continuation coefficients and the stage-minimization rule. It is not optimized.
- `\tilde V^\pi_t`: Separable continuation approximation for a vehicle-state vector. Its value is obtained by adding the location-component values across `\mathcal I`.
- `\tilde V^\pi_{it}`: One-dimensional convex piecewise-linear component for location `i` at time `t`. Its relevant integer arguments run from zero through `R`, its value at zero is zero, and any nondifferentiability points occur at positive integers.
- `\tilde v^\pi_{it}(q)`: Supplied slope on unit segment `q`. It is the component value at integer `q` minus the component value at the preceding integer. At an integer vehicle count, the component value is reconstructed by adding the first as many slopes as that count. Between consecutive integers, linear interpolation applies; no extrapolation outside the interval from zero to `R` is required.
- `\tilde v^\pi_{j,t+1}(q)`: Continuation coefficient used at destination `j` in the current stage. For each destination and continuation time, the `R` slopes are finite and nondecreasing in `q`. They may have either sign.
- `\tilde v^\pi_{j,T+1}(q)`: Explicitly supplied terminal continuation slopes consumed by the last stage. They satisfy the same normalization, convexity, finiteness, and segment-count requirements as other continuation data.

A complete horizon instance must supply continuation coefficients for every stage, including the final stage. No terminal numerical values or terminal construction law are prescribed. Missing terminal coefficients make the instance incomplete; they must not be replaced with zero by default. When `R` is zero, all slope vectors are empty and each component has only the zero-count argument, with value zero.

Use the supplied dispatch costs, including any existing perturbations. Compare decisions only on the specified objective. Equal slopes can yield several segment assignments for the same dispatch. If distinct physical dispatches tie, the trajectory depends on the chosen minimum-cost action.

## Decision variables

For the current `t` in `\mathcal T`:

- `x_{ijlt}`: Nonnegative integer number of vehicles sent from origin `i` to destination `j` using mode `l`. There is one variable for every ordered pair in `\mathcal I` and every mode in `\mathcal L`.
- `r_{j,t+1}`: Nonnegative integer number of vehicles at destination `j` next period, determined by current arrivals. There is one variable per location in `\mathcal I`.
- `z_{j,t+1}(q)`: Nonnegative integer usage of continuation segment `q` at destination `j`. There is one variable per destination and segment; each has capacity one. These variables embed continuation values, not additional vehicle or load types.

The vector names `x_t`, `r_{t+1}`, and `z_{t+1}` collect their respective stage components. The next-state vector remains endogenous until the current stage is solved.

## Objective (11)

Minimize the combined immediate dispatch cost and continuation cost over `x_t`, `r_{t+1}`, and `z_{t+1}`.

For the immediate part, for every origin `i` and destination `j` in `\mathcal I` and mode `l` in `\mathcal L`, multiply the dispatched count `x_{ijlt}` by its supplied unit cost `c_{ijlt}`, then add these contributions.

For the continuation part, for every destination `j` in `\mathcal I` and every segment index `q` from one through `R`, multiply segment usage `z_{j,t+1}(q)` by its supplied slope `\tilde v^\pi_{j,t+1}(q)`, then add these contributions.

This objective trades off current operating economics against the estimated future consequences of the next vehicle distribution. It is minimized separately in each period, not summed into a joint horizon optimization.

## Constraints

### Origin vehicle balance (12)

For each origin `i` in `\mathcal I`, at the current `t`, add `x_{ijlt}` over every destination `j` in `\mathcal I` and every mode `l` in `\mathcal L`. This total must equal the supplied available count `r_{it}`. Every currently available vehicle must be assigned a movement, including an allowed self-movement where appropriate.

### Next-state arrival balance (13)

For each destination `j` in `\mathcal I`, at the current `t`, add `x_{ijlt}` over every origin `i` in `\mathcal I` and every mode `l` in `\mathcal L`. This total must equal `r_{j,t+1}`. One-period travel therefore turns current dispatch arrivals into the next-period state. Retain this balance separately from the continuation count balance.

### Continuation count balance (14)

For each destination `j` in `\mathcal I`, at the current `t`, add `z_{j,t+1}(q)` over all segment indices from one through `R`. This total must equal `r_{j,t+1}`. Each next-period vehicle is represented by one unit of segment usage. When `R` is zero, the empty segment total is zero, so the next-state count must also be zero.

### Observed load availability (15)

For every origin `i` and destination `j` in `\mathcal I` and every mode `l` in `\mathcal L`, at the current `t`, the dispatch count `x_{ijlt}` must not exceed `d_{ijlt}`. Loaded dispatches cannot cover more loads than are currently observed. For empty mode, the availability is positive infinity and provides no finite restriction; omitting that tautological row does not replace it with a finite capacity.

### Unit segment capacities (16)

For each destination `j` in `\mathcal I` and each segment index `q` from one through `R`, at the current `t`, `z_{j,t+1}(q)` must not exceed one. Each unit continuation segment can therefore be used at most once. This rule may be represented as a variable upper bound. No ordering constraints between consecutive segments are imposed.

### Dispatch integrality (17)

For every origin `i` and destination `j` in `\mathcal I` and every mode `l` in `\mathcal L`, at the current `t`, `x_{ijlt}` must be a nonnegative integer. Dispatches count indivisible vehicles and cannot be negative.

### Next-state integrality (17)

For every destination `j` in `\mathcal I`, at the current `t`, `r_{j,t+1}` must be a nonnegative integer. Retain this explicit variable domain even though it also follows from arrival balance and integer dispatches.

### Segment integrality (17)

For every destination `j` in `\mathcal I` and every segment index `q` from one through `R`, at the current `t`, `z_{j,t+1}(q)` must be a nonnegative integer. Together with its unit capacity, this restricts segment usage to zero or one.

## Why the continuation embedding is exact

At each destination, the continuation count balance fixes the number of occupied segments to the next-state vehicle count. Unit capacities and integrality allow each segment to contribute at most one unit. Because slopes are nondecreasing and the objective is minimized, the optimal continuation contribution is the total of the lowest required slopes, which is the supplied component value at that next-state count.

Equal slopes may permit different optimal segment selections without changing this value. A prefix-order restriction on `z_{j,t+1}(q)` is neither required nor included. Arrival balance and continuation count balance remain distinct. Fleet conservation follows from the physical balances; no extra conservation row or extra state-capacity constraint is introduced.

## Policy definition and sequential operation

### Policy definition (10)

`X_t^\pi` maps the current state `r_t` and current observation `d_t` to the optimal dispatch vector. `R_{t+1}^\pi` maps the same inputs to its generated next-state vector. The physical pair is chosen from `\mathcal Y(r_t,d_t)` by minimizing immediate dispatch cost plus the supplied next-period continuation approximation. The stage model above is the explicit segment embedding of that rule. Exact optimal-policy Bellman equations are not additional conditions on `\pi`.

### Trajectory recursion (18)

`x_t^{\pi d}` and `r_t^{\pi d}` denote the dispatch and state trajectories generated by policy `\pi` along realization `d`. Initialize `r_1^{\pi d}` with `r_1`. For each `t` in `\mathcal T`, apply `X_t^\pi` and `R_{t+1}^\pi` to the current trajectory state and observation `d_t`; record the dispatch and use the generated next state as the following period's input. Execute all `T` stages, including the last stage with explicitly supplied terminal continuation slopes. Future realized loads must not enter an earlier solve.

## Actual cumulative cost and terminal distinction

`F_t^\pi` denotes actual cumulative dispatch cost from period `t` onward for a given state and remaining realized load trajectory. Under recursion (5), add the current dispatch cost obtained from `c_t` and `X_t^\pi` to the following period's actual cumulative cost, evaluated at the state generated by `R_{t+1}^\pi` and the remaining observations. The actual-cost function `F_{T+1}^\pi` is zero.

Expansion (6) therefore adds actual dispatch costs over every period along the recursively generated state trajectory. Do not add continuation estimates to this reported cost. Nonzero terminal continuation slopes can affect the final dispatch choice without being counted as realized dispatch expenditure.

Expected total cost is the conditional expectation of `F_1^\pi` over random load trajectories given `r_1`. Numerical evaluation requires a separately specified load law. Actual cumulative cost need not be separable, and the supplied `\tilde V^\pi_t` is not required to equal expected actual cumulative cost. The zero boundary for `F_{T+1}^\pi` imposes no zero boundary on `\tilde V^\pi_{T+1}`.

With finite dispatch costs and complete finite continuation data, every stage is an integer linear min-cost-flow formulation directly representable by linear constraints and an integer linear objective. This representability does not resolve the incompatible-mode infinite-cost convention or supply missing terminal data.

In the medium instance, the two local loaded destinations are the previous and next location on the ring, in that order. Other loaded arcs use the remote limit. A stationary empty vehicle incurs the idle cost. Other empty arcs and remote loaded arcs use the remote cost rule, with zero-based origin, destination and period indices. The two modes are numbered zero for empty and one for loaded. The first marginal cost is the intercept, and each successive unit adds the increment.

## Large instance with two vehicle types

The large instance covers one dispatch period. Each vehicle type has its own initial supply at each origin. Assign each vehicle once to an empty move or a loaded move. The two types share the available load on each origin, destination and cargo class. A loaded movement consumes one unit of that load. Empty movements have no load limit.

Let $v$ index the vehicle type, $i,j$ the origin and destination, $\ell=0$ an empty move, $\ell>0$ a cargo class and $q$ a cost segment. Write $S$ for supply, $D$ for loads, $c$ for movement costs, $w$ for widths and $a$ for marginal costs. The variables $x,r,z$ denote dispatch, stock and segment flow.

$$
\begin{aligned}
\min\quad &\sum_{v,i,j,\ell}c_{vij\ell}x_{vij\ell}
             +\sum_{v,j,q}a_{vjq}z_{vjq}\\
&\sum_{j,\ell}x_{vij\ell}=S_{vi},\quad
  \sum_v x_{vij\ell}\le D_{ij\ell}\quad(\ell>0),\\
&r_{vj}=\sum_{i,\ell}x_{vij\ell}=\sum_q z_{vjq},\quad
 0\le z_{vjq}\le w_{vq},\quad x_{vij\ell}\in\mathbb Z_{\ge 0}.
\end{aligned}
$$

Minimize dispatch cost plus the continuation cost of the resulting vehicle stocks. For each vehicle type and destination, the arriving stock equals the total flow on its cost segments. Fill segments in order of increasing marginal cost up to their widths. Report dispatch by type, stocks and segment flows.
