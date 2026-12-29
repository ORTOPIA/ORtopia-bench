# Population staffing with optimal dynamic service allocation

## Operating setting and decision order

A call center serves multiple customer classes through pools of agents with different service capabilities. Each class has its own waiting queue with unlimited capacity. Call arrival rates can vary over time and are themselves random. Customers may abandon after accumulating enough time in queue. The manager chooses staffing for one fixed segment, then allocates the available staff to eligible service activities as the segment unfolds.

The population problem takes the joint arrival intensity law and the other operating primitives as given. Before the segment and before observing its realized demand, the manager chooses deterministic staffing `b`. That choice applies throughout the segment. The manager also chooses a service allocation policy `X` for that staffing. At each operating time, the policy can respond to the intensity and event histories available through that time. The objective evaluates the policy under the population law of the operated segment. Historical arrival records belong to a separate data-driven staffing comparison.

## Sets and indices

- `\{1,\ldots,m\}` is the set of customer classes, indexed by `i`. The class count `m` is a positive integer.
- `\{1,\ldots,r\}` is the set of server pools, indexed by `k`. The pool count `r` is a positive integer.
- `\{1,\ldots,\ell\}` is the set of service activities, indexed by `j`. The activity count `\ell` is a finite nonnegative integer. Each activity has exactly one class `i(j)` and exactly one pool `k(j)`, drawn from their respective sets. A class or pool may have no associated activities.
- `[0,T]` is the continuous staffing segment. The duration `T` is finite and nonnegative. The current operating time is `t`, and `s` denotes time within an operating history or integral. Both endpoints are included.
- `\{1,2,3\}` is the set of clock types, indexed by `d`, for arrivals, service completions and abandonments, in that order. `[0,\infty)` is the domain of the internal clock time `u`.
- `\mathcal X(b)` is the set of admissible dynamic service controls for the chosen staffing. Membership requires the path and information conditions below and the existence of nonnegative processes `Z` and `Q` satisfying the operating constraints jointly throughout the segment.

## Input parameters and derived data

- `\Lambda` is the joint population arrival intensity process, with class components `\Lambda_i(t)`. Its law may be any joint law of nonnegative continuous paths for which each class has finite expected integrated intensity over the segment. The joint law governs dependence across classes and times. Given `\Lambda`, the class arrival processes are conditionally independent for almost every intensity path. For each class and time, the conditional mean arrival count is its integrated intensity up to that time.
- `N_i^{(d)}` is the unit-rate Poisson process for class `i` and clock type `d`. All these clocks start at zero, are mutually independent and are jointly independent of `\Lambda`. The service and abandonment clocks are evaluated at times that depend on the operated system, so independence of the underlying clocks alone gives no independence claim for the resulting counts.
- `\mu_j` is the finite, strictly positive service rate for activity `j`. Service times for that activity are exponential with mean equal to the reciprocal of `\mu_j`. Service times are independent of one another and of the arrival processes.
- `\gamma_i` is the finite, strictly positive impatience rate for class `i`. A customer's patience `\tau` is exponential with mean equal to the reciprocal of `\gamma_i`. Patience times are independent across customers and independent of service times and arrival processes. A customer abandons when accumulated time in queue reaches `\tau`. Time spent in service is excluded from that accumulation.
- `c` has `r` finite real entries. Each `c_k` is the cost of employing one server in pool `k` for the entire segment. `p` has `m` finite real entries. Each `p_i` is the penalty charged per abandonment of class `i`.
- `A` has `r` rows and `\ell` columns. For every pool `k` and activity `j`, `A_{kj}` is one when that pool is `k(j)` and zero otherwise.
- `B` has `m` rows and `\ell` columns. For every class `i` and activity `j`, `B_{ij}` is one when that class is `i(j)` and zero otherwise.
- `R` has `m` rows and `\ell` columns. For every class `i` and activity `j`, `R_{ij}` is the rate `\mu_j` when that class is `i(j)` and zero otherwise.
- `\Gamma` is a square matrix with `m` rows and columns in class order. Its diagonal entry for class `i` is `\gamma_i`, and every off-diagonal entry is zero. It converts queue levels into instantaneous class abandonment intensities.

### Optional finite representation of the arrival law

One exact input representation uses a nonempty finite mixture of joint piecewise affine paths. Each path has a finite, strictly positive weight. Its probability is that weight divided by the total weight. One path is selected for the entire segment and supplies the intensities of all classes. The path specifies finite nonnegative rates for every class at every knot. For a positive-duration segment, it has at least two strictly increasing knots, starting at zero and ending at `T`. For zero duration, it has one knot at zero. Each class rate is interpolated linearly between successive knots, and integrated intensity is obtained by integrating the resulting pieces up to the evaluation time, including a partial piece when needed. This representation instantiates `\Lambda` within the general continuous-path domain and preserves the continuous-time operating model.

## Decisions and system state

- `b` belongs to `\mathbb R_+^r`. Its component `b_k` is the nonnegative real staffing level of pool `k` for the entire segment.
- `X` is a stochastic service allocation process in `\mathcal X(b)`. Its component `X_j(t)` is the nonnegative real amount of staffing engaged in activity `j` at time `t`. The staffing and allocation domains allow fractional values.
- `Z` and `Q` are endogenous processes taking values in `\mathbb R_+^m`. The component `Z_i(t)` is the total number of class `i` customers present, including customers in service. The component `Q_i(t)` is the class amount waiting for service. The pair is almost surely uniquely determined for a given admissible control. `F_i(t)`, `S_i(t)` and `H_i(t)` are the cumulative event counts constructed below.

## Objective

For any admissible staffing and allocation pair, `\mathcal J(b,X)` adds the whole-segment staffing cost to the expected abandonment cost. For staffing, multiply `c_k` by `b_k` for each pool `k` and add the amounts across all pools. Apply each whole-segment staffing charge once. For abandonment, take the expected count `H_i(T)` for each class `i`, multiply it by `p_i` and add the amounts across all classes. The expectation is over the population law, including the arrival intensities and the Poisson clock randomness under the chosen policy.

Equivalently, for every admissible pair, apply `\Gamma` to `Q` at each time, weight the resulting class intensities by their entries in `p`, add over all classes, integrate over `[0,T]` and take the population expectation. In class `i`, this weights `Q_i(s)` by the product of `p_i` and `\gamma_i`. The expected abandonment count equals the expected integrated abandonment intensity for that class. The integral is integrable because the queue is bounded by the headcount, the headcount by cumulative arrivals so far, and those arrivals by `F_i(T)`, whose finite expectation is the expected full-segment integrated arrival intensity.

For each fixed `b`, the inner infimum of `\mathcal J(b,X)` over `\mathcal X(b)` defines `\mathcal V(b)`. The outer problem takes the infimum of `\mathcal V(b)` over all nonnegative real staffing vectors. When that infimum is attained at `b_*`, the value at that staffing is `\mathcal V_*`. Zero optimal cost is possible. If any staffing coefficient is negative, staffing in its pool can increase without bound under the admissible zero-service policy, giving an outer infimum of minus infinity. Strictly positive staffing coefficients support the compact-sublevel argument for attainment. The staffing domain in the outer problem is the full nonnegative real orthant.

## Constraints

### Arrival count construction (1)

For every class `i` and every `t` in `[0,T]`, integrate `\Lambda_i(s)` from the segment start through `t` and use that accumulated intensity as the internal time of `N_i^{(1)}`. The clock reading is `F_i(t)`, the cumulative arrival count. A zero accumulated intensity gives a zero count.

### Service completion count construction

For every class `i` and every `t` in `[0,T]`, obtain the instantaneous class service intensity at each time `s` by weighting `X_j(s)` by `R_{ij}` and adding across all activities `j`. In effect, only activities serving that class contribute, each at its own rate `\mu_j` per unit of allocated staffing. Integrate the intensity from the start through `t`. Evaluating `N_i^{(2)}` at that accumulated internal time gives `S_i(t)`, the cumulative service completion count.

### Abandonment count construction

For every class `i` and every `t` in `[0,T]`, the instantaneous class abandonment intensity at `s` is the queue amount `Q_i(s)` multiplied by `\gamma_i`. Integrate that intensity from the start through `t` and evaluate `N_i^{(3)}` at the resulting internal time. The reading is `H_i(t)`, the cumulative abandonment count. An empty queue contributes zero instantaneous intensity.

### Pool capacity (2)

For every pool `k` and every `t` in `[0,T]`, use row `k` of `A` to add the components `X_j(t)` of all activities belonging to that pool. This total must be at most `b_k`. The inequality applies separately to each pool and permits unused capacity.

### Queue balance and domain (3)

For every class `i` and every `t` in `[0,T]`, use row `i` of `B` to add the allocations `X_j(t)` serving that class. Subtract this in-service amount from `Z_i(t)` to obtain `Q_i(t)`. The result must be nonnegative for each class, so service cannot use more customers than are present. The class buffer has unlimited waiting capacity.

### Headcount balance and domain (4)

For every class `i` and every `t` in `[0,T]`, `Z_i(t)` is the cumulative arrivals `F_i(t)` less both the cumulative service completions `S_i(t)` and the cumulative abandonments `H_i(t)`. The resulting headcount must be nonnegative. This balance holds jointly with the queue balance, since the queue determines the abandonment intensity. At time zero all integrated clocks and their counts are zero. The balances and nonnegativity therefore force `Z`, `Q` and `X` to start at zero, with the result for `X` following from every activity belonging to a class. In a zero-duration segment all counts and abandonment costs are zero, leaving only the staffing cost. With no activities, the activity vector and matrix columns are empty, service intensity is zero and every customer still present is waiting.

### Service control path domain

At every `t` in `[0,T]`, `X(t)` belongs to `\mathbb R_+^\ell`. The sample paths of `X` are right-continuous with left limits and are Lebesgue-integrable over the segment. In particular, the time integral of total allocation across all activities is finite.

### Control filtration and nonanticipation

For each `t` in `[0,T]`, `\mathcal F_t` is the sigma-algebra generated by `\Lambda_i(s)`, `F_i(s)`, `S_i(s)` and `H_i(s)` for all classes `i` and all times `s` from zero through `t`. The policy is adapted to this filtration, so `X(t)` must be measurable with respect to `\mathcal F_t`. The current allocation can use the histories of rates, arrivals, service completions and abandonments through the current time. Any latent mixture path is available to the policy only to the extent that these histories reveal it.

## Submitting a staffing policy

Set `case_id` to the input’s `id`. Choose a nonnegative real staffing level per pool before observing demand. Activities are numbered from 1 in input order. The template represents a rule for every possible current population vector. For each class, give strictly increasing integer thresholds starting at zero. Each threshold starts a cell ending just before the next threshold. The final cell is unbounded. For each combination of cells, list one nonnegative reservation per activity, in lexicographic order of the cell indices with the last class varying fastest. Check each class total against its cell minimum and each pool total against staffing. These constraints apply even to unvisited cells.

At each event use the row for the current population. If `fill_residual` is true, assign remaining customers and staff in `priority` order, a permutation of the activity IDs. Otherwise allow idle capacity. A pure priority policy uses `rule` equal to `greedy_priority` with only `staffing` and `priority`. Neither representation can look ahead. These are supported submission formats for the continuous-time model.

The checker draws a joint arrival-rate path with probability proportional to its weight, interpolates the rates linearly between knots and simulates arrivals, service and abandonment from the empty state. It independently evaluates the policy on 384 paths, reporting the mean staffing-plus-abandonment cost and a 99% confidence interval. The registered bounds concern the population expectation. A sample mean alone cannot establish a bound improvement or optimality.

The earlier certificate format remains supported. In that format submit the generated solution containing `heldout` together with `policy.npz`, `policy_meta.json`, `dispatch_matrix.npz`, `audit.json` and `runtime.json`. For one JSON file place their Base64 contents under `attachments_base64` with those exact filenames as keys.
