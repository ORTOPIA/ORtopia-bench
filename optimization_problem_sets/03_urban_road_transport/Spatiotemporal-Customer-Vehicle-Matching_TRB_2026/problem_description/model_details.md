# Continuum optimal control of spatiotemporal random bipartite matching

## Scenario and background

A mobility operator periodically matches customers requesting service with available vehicles. A longer pooling interval gives the operator more opportunities to find a match, while customers wait longer for the next matching decision. The operator chooses one pooling interval for the entire region and a separate maximum matching radius for demand originating in each zone. A vehicle may serve a customer across a zone boundary if the pair is within the customer's cutoff.

Within each zone, demand and available supply arrive as independent Poisson processes. Their intensities are spatially homogeneous within the zone and may vary over time. The model follows mean densities over continuous time. Its local matching estimates assume a fixed partition into approximately round, internally homogeneous zones, each large enough to contain at least a few vertices of each type. Densities are assumed to vary slowly over space and time.

## Sets and indices

- `Z` is the set of zones. The zone index `z` runs from one through `|Z|` in the fixed order used for all zonal data, states, and controls.
- `[0,\mathcal T]` is the closed planning interval. The time index `t` ranges over every instant from zero through the terminal time `\mathcal T`.
- `i` is the integer demand index in the local matching estimates. Its range starts at one and ends at the current mean demand count in the zone. For each `i`, the integer `k` indexes supply neighbors in order of increasing distance, from rank one through rank `i`. Both estimates also include a separate contribution at rank `i`.

## Parameters

- `|Z|` is a positive integer. `\mathcal T` is a finite, strictly positive duration. `V_z` is the fixed, finite, strictly positive volume of zone `z`.
- `D` is the positive integer dimension of the ambient space. `p` is the finite real exponent of the spatial metric `L^p` and is at least one. `\mathrm{du}` and `\mathrm{tu}` are the distance and time units. Volume is measured in the distance unit raised to the power `D`. Mean vehicle speed is one distance unit per time unit, so expected matching distance gives the numerical mean time a vehicle spends traveling to its customer.
- `R` is the radius of a unit-volume hyper-ball in this metric. To compute it, evaluate the gamma function `\Gamma` at one plus the quotient of `D` by `p`, and take the positive root of order `D` of the result. Divide that root by twice the gamma function evaluated at one plus the reciprocal of `p`. The equal-volume radius `R_{V_z}` is obtained by multiplying `R` by the positive root of order `D` of `V_z`.
- `\lambda_z(t)` and `\mu_z(t)` are the given nonnegative demand and available-supply arrival intensities, respectively, per unit volume per unit time. To obtain the mean number of arrivals of either type over a time interval, integrate its intensity over that interval and multiply by `V_z`. The control problem uses the intensities directly.
- For models that encode time-varying intensities with continuous piecewise-affine profiles, each profile has at least two finite time and rate pairs. The knot times increase strictly from zero to `\mathcal T`. Use the specified values at the knots and interpolate linearly between consecutive knots. Each zone and each arrival type can have its own knot times. These knots describe the input profiles only.
- `m_z(0)` and `n_z(0)` are the prescribed finite initial densities of demand and available supply, respectively. Initial demand density is nonnegative, and initial available-supply density is at least as large. Each zonal input array has one entry per zone in zone order. In zero-based storage, its position is one less than the zone label.
- `M` is the order of the conditional distance moment. It is fixed at one, so the distance entering the cost is a conditional mean.

## Variables

### Decision Variables

The operator jointly chooses the entire control trajectory `\mathbf u(\cdot)`. At every time `t`, the first coordinate of the column `\mathbf u(t)` is `\tau(t)`, the real-valued pooling interval shared by all zones, measured in time units. The remaining coordinates are the real-valued controls `r_z(t)` in zone order. Each is the dimensionless fraction of `R_{V_z}` that sets the maximum matching distance for demand in that zone. There is one interval trajectory for the region and one radius trajectory per zone.

### State variables

The dependent state column `\mathbf x(t)` contains all demand densities `m_z(t)` in zone order, followed by all available-supply densities `n_z(t)` in the same order. Each is a real mean number of vertices per unit volume. The initial data and the two density dynamics determine their evolution under the chosen controls. Even with a single zone, the controls and states are functions on the full continuous planning interval.

## Objective (33)

Choose `\mathbf u(\cdot)` to minimize the terminal penalty `\phi` evaluated at `\mathbf x(\mathcal T)` plus the running cost accumulated over `[0,\mathcal T]`. Accumulate the latter by integrating `\mathcal L` with respect to time, using `\mathbf x(t)` and `\mathbf u(t)` at each instant. The terminal penalty counts vertices left at the horizon. The running cost estimates travel to matched demand and waiting by new and unmatched demand.

## Constraints and defining relations

### Local profile

For every `z` in `Z` and every `t` in `[0,\mathcal T]`, form `\chi_z(t)` from `m_z(t)`, `n_z(t)`, `r_z(t)`, and `V_z`, in that order. At a fixed time, `\boldsymbol\chi` collects all zonal profiles in zone order. For the region-wide matching process, estimate the origin zone's match probability `p_z(\boldsymbol\chi)` and distance `d_z(\boldsymbol\chi)` using the homogeneous matching quantities evaluated at its local profile. The distance approximation uses the within-zone distance `d_z^l(\boldsymbol\chi)` when the zone has sufficiently many neighbors and surrounding zones have unbalanced demand and supply. These are qualitative spatial assumptions.

### Local matching probability (30)

For every zone `z` and time `t`, `p[\chi_z(t)]` estimates the probability that a demand vertex finds a match within its cutoff. Obtain the mean demand count by multiplying `m_z(t)` by `V_z`, and the mean supply count by multiplying `n_z(t)` by `V_z`. Raise `r_z(t)` to the power `D` to obtain the cutoff argument for the beta functions.

For each demand index `i`, divide the number of demand indices preceding `i` by the mean supply count. For each rank `k` from one through `i`, raise this fraction to the power one less than `k` and multiply the result by the complement of the fraction. Use the resulting weight for that rank. Include a second contribution at rank `i` whose weight is the same fraction raised to the power `i`.

For each contribution, evaluate the regularized incomplete beta function `I_s(a,b)`. Its argument `s` is the cutoff argument, its first shape `a` is the rank of that contribution, and its second shape `b` is the mean supply count minus that rank plus one. This function gives the fraction of the complete beta integral lying below the cutoff argument. Multiply each value by its weight, total all contributions for all `i`, and divide by the mean demand count. This gives the prescribed probability estimate wherever its terms are defined.

### Local conditional matching distance (30)

For every zone `z` and time `t`, `d[\chi_z(t)]` estimates the distance per successfully matched demand vertex. Use the same counts, cutoff argument, ranges of `i` and `k`, and both rank contributions described for the probability. For each contribution, evaluate the lower incomplete beta function `\mathrm B` at the cutoff argument with the rank as its first shape and the mean supply count minus the rank plus one as its second shape. Use this value as the denominator. For the numerator, use the lower incomplete beta function at the same cutoff argument and second shape, increasing the first shape by the reciprocal of `D`.

Divide each numerator by its own rank's denominator and multiply by the corresponding pre-cutoff weight. Total the contributions for all `i`, divide by the mean demand count, and scale by `R_{V_z}`. This averages the rank-specific conditional first moments with the original rank weights. The local estimates and the running-cost approximation specify no numerical error tolerance.

Both local estimates leave the integer-index sum unspecified when the mean demand count is nonintegral. At zero demand density, both count normalizations are undefined. Zero supply density also makes the rank fractions undefined and, under the supply–demand ordering, implies zero demand density. These evaluation limits apply to the evolving real-valued states as well as to their initial values.

### Terminal penalty (34)

At `\mathcal T`, add `m_z(\mathcal T)` and `n_z(\mathcal T)` in each zone `z` in `Z` and multiply the result by that zone's `V_z`. Sum the resulting mean counts over all zones to obtain `\phi` at the terminal state. Each leftover demand vertex and each leftover available-supply vertex contributes one unit to the count.

### Running cost (35)

At each `t` in `[0,\mathcal T]`, evaluate `\mathcal L` by adding three cost rates for each `z` in `Z` and summing the zonal rates directly, with unit weight for each zone.

- For travel to matched demand, multiply `m_z(t)` by `p[\chi_z(t)]` to obtain the matched demand density in a pooling interval. Multiply by `d[\chi_z(t)]` and divide by `\tau(t)` to obtain the travel cost rate.
- For waiting by new demand, multiply `\lambda_z(t)` by half of `\tau(t)`, the mean wait within the interval.
- For further waiting by unmatched demand, multiply `m_z(t)` by the complement of `p[\chi_z(t)]`. Use this remaining demand density directly as the third cost rate.

### Demand density dynamics (36)

For every zone `z` throughout `[0,\mathcal T]`, the time derivative of `m_z(t)` is `\lambda_z(t)` less the matched-pair removal rate. Compute that rate by multiplying `m_z(t)` by `p[\chi_z(t)]` and dividing by `\tau(t)`. Demand accumulates through arrivals and leaves the pool through successful matches.

### Available-supply density dynamics (36)

For every zone `z` throughout `[0,\mathcal T]`, the time derivative of `n_z(t)` is `\mu_z(t)` less the same matched-pair removal rate. Each successful match consumes one available supply vertex, so the removal rate uses `m_z(t)` multiplied by `p[\chi_z(t)]` and divided by `\tau(t)`.

### Initial demand state

For every `z` in `Z`, start the demand trajectory `m_z(t)` at the given zonal value `m_z(0)` at time zero. This fixes the demand already waiting when the planning interval begins.

### Initial available-supply state

For every `z` in `Z`, start the available-supply trajectory `n_z(t)` at the given zonal value `n_z(0)` at time zero. This fixes the supply available for service at the start of planning.

### Nonnegative demand density

For every zone `z` and every `t` in `[0,\mathcal T]`, `m_z(t)` must be at least zero. It represents a real mean density, including the possibility of an empty demand pool.

### Supply–demand ordering

For every zone `z` and every `t` in `[0,\mathcal T]`, `n_z(t)` must be at least `m_z(t)`. This also ensures nonnegative available-supply density. Because matching removes the same density from both pools, the supply surplus at any time is the initial surplus plus the accumulated integral of `\mu_z(t)` less `\lambda_z(t)`. This surplus must stay nonnegative. For piecewise-affine inputs, use the combined knots of both profiles and check the resulting quadratic surplus at both ends of each segment and at every interior stationary point.

### Zonal lower bound on the shared pooling interval (37)

For every zone `z` and every `t` in `[0,\mathcal T]`, multiply `\lambda_z(t)` by `V_z` to obtain the instantaneous demand arrival rate for the whole zone. For a positive rate, `\tau(t)` must be at least its reciprocal. The shared interval must meet the largest of these zonal lower bounds, allowing at least one expected new demand arrival in every zone when evaluated at its current rate. At zero demand intensity the reciprocal is undefined, and a finite interval cannot meet this arrival requirement.

### Pooling interval upper bound (37)

At every `t` in `[0,\mathcal T]`, `\tau(t)` must be at most the full duration `\mathcal T`, including near the terminal time. For positive rates, the lower and upper pooling bounds are compatible precisely when every zone's instantaneous demand arrival rate, multiplied by the full horizon duration, is at least one at every time.

### Normalized radius bounds (37)

For every zone `z` and every `t` in `[0,\mathcal T]`, `r_z(t)` lies between zero and one, inclusive. Multiply it by `R_{V_z}` to obtain the physical cutoff for demand originating in that zone. A pair farther apart than this cutoff is infeasible.

Where the positive counts support the rank estimate, a radius fraction of one gives match probability one and the untruncated mean distance at the zone's volume scale. At a radius fraction of zero, the probability is zero and both incomplete beta functions in each distance ratio vanish. The conditional distance and its product with the match probability both tend to zero as the radius approaches zero from above. Their values at the endpoint itself are unspecified.

## The ten published instances

The ten instances specify each zone’s volume, initial demand count and excess supply. Demand and supply have equal, constant arrival rates within each zone. The original control problem permits a common time-varying pooling interval and a local radius in each zone. Evaluate a feasible continuous-time policy over the input horizon and report its cost in the units of (33). The half-step time grid, two choices of constant pooling interval and four radius choices define a separate finite approximation.

The registered control uses full zonal radii and one common interval of four. With the specified rates, both densities stay constant. The exact rank-weighted distance, waiting term and terminal cost give its rational cost and the original problem’s upper bound. A separate lower bound follows from unavoidable waiting and the terminal supply surplus. In every instance the two bounds differ.
