# Single-period data-driven newsvendor under true expected cost

## Scenario and information at ordering

A retailer orders one perishable product for a single sales period. Demand above the order quantity goes unmet. Units left unsold at the end of the period are discarded.

The retailer knows the unit costs and observes the demand history before placing the order. The history is the retailer’s only information about the true demand law `F`. Sales-period demand `D` is realized after the order is placed. The true law is used to define expected cost and, when available for reference, to evaluate orders and compute the known-law benchmark.

## Sets and indices

- `\{1,\ldots,N\}` is the set of demand-history observation indices, consisting of consecutive integers from one through `N`.
- `k` identifies one observation. `D^k` is the random draw at that index and `d^k` is its observed value. Repeated values retain their own indices.

## Parameters and demand data

- `b` is the fixed, finite, strictly positive cost per unit of unmet demand.
- `h` is the fixed, finite, strictly positive cost per unsold unit discarded at the end of the period.
- `N` is a positive integer giving the exact number of observations available at ordering.
- `(d^1,\ldots,d^N)` is the observed history. Every entry is a finite real number in product units. Retain all entries, including duplicates and negative values.
- `F` is the cumulative distribution function of `D`. At every real threshold it gives the probability that `D` is at or below that threshold. It is nondecreasing and right-continuous, with limits of zero at negative infinity and one at positive infinity. The model permits arbitrary real-valued demand laws, including laws with atoms or negative demand values.
- `(D^1,\ldots,D^N)` is the random history before observation. The draws are mutually independent and each has cumulative distribution function `F`. At any collection of real thresholds, the probability that every draw is at or below its own threshold is the product of the corresponding probabilities from `F`. The observed history is a realization of this sample. When generating a history under this law, retain draws of either sign without clipping or resampling based on sign.
- The critical fractile is the share of the combined unit costs `b` and `h` attributable to `b`. It lies strictly between zero and one and is the threshold used for both the population and sample quantiles.

## Decision variable

`q` is the single continuous order quantity, measured in product units. The retailer chooses it after observing the history and before observing `D`.

## Objective

Minimize the true expected cost `C(q)` over admissible values of `q`. For each realization of `D`, charge `b` per unit by which demand exceeds the order and `h` per unit by which the order exceeds demand. Each charge is zero unless its corresponding excess is strictly positive. Equivalently, the positive-part operation `x^+` keeps a positive value of `x` and returns zero for a nonpositive value.

Add the two charges for each realization and take their expectation over sales-period demand under `F`. This expectation ranges over the true demand law, with no observation index in the population objective. It is finite at every finite order quantity exactly when the expected absolute value of `D` is finite. If that expected absolute value is infinite, `C(q)` is positive infinity for every finite order quantity.

## Constraint

### Nonnegative order quantity

The sole feasibility restriction applies once to the scalar `q`. The order must be at least zero. Zero represents placing no order, and every finite real quantity above zero is admissible.

## Known-law population benchmark

When `F` is available, `q^*` is the infimum over all real thresholds at which `F` reaches or exceeds the critical fractile. Use the leftmost threshold crossing, with the probability at a threshold including any mass at that threshold. The infimum is a finite real number and is taken over the entire real line. Preserve the raw value of `q^*`, including when it is negative. It is feasible as an order exactly when it is nonnegative.

When costs are finite, `C(q)` is convex. Its right derivative at `q` is obtained by multiplying the combined unit costs by the probability that `D` is at or below `q`, then subtracting `b`. Its left derivative uses the probability that `D` is strictly below `q` in the same calculation. At `q^*`, the probability strictly below the quantile is at most the critical fractile, and the probability at or below it is at least the critical fractile. Thus the left derivative is nonpositive and the right derivative is nonnegative there. When `q^*` is feasible, it is the smallest feasible minimizer, and `C(q^*)`, the true expected cost at that quantile, is the minimum feasible cost. When the raw quantile is negative and costs are finite, zero is the smallest feasible minimizer. Computing the known-law benchmark requires access to `F`, which the observed history generally does not determine.

## Linked sample-average approximation

In the sample-average approximation, `\widehat C_N(q)` is the average of the same underage and overage charges evaluated at the observed values `d^k` for all history indices `k`. Give each observation a weight equal to the reciprocal of `N` and minimize this average over nonnegative real orders.

The empirical cumulative distribution function `\widehat F_N(q)` gives the fraction of the `N` draws at or below the threshold `q`. Before observation it is computed from the random draws `D^k`. After observation it uses the realized values `d^k`. Each indexed entry contributes its own weight, even when values coincide. The raw sample quantile `\widehat Q_N` is the infimum over all real thresholds where this empirical fraction reaches or exceeds the critical fractile. Equivalently, sort all observations in ascending order, multiply the critical fractile by `N`, and use the observation at the rank given by the smallest integer at least as large as that product. Count repeated values separately and start ranks at one.

`\widehat Q_N` is random before the history is observed. If it is nonnegative, it is the smallest feasible minimizer of the sample-average cost. If it is negative, retain the raw statistic, and zero is the smallest feasible minimizer of the sample-average cost. Population performance of the sample order is evaluated using `C(q)` under `F`.

## Relative-regret evaluation

For the feasible-order comparison, check that both raw quantiles `\widehat Q_N` and `q^*` are nonnegative. When both true expected costs are finite, regret is the true expected cost at `\widehat Q_N` minus the benchmark cost `C(q^*)`. Relative regret divides that difference by `C(q^*)` and is defined here when the benchmark cost is strictly positive. The tolerance `\epsilon` is a finite, strictly positive scalar. The relative-regret test passes when the ratio is at most `\epsilon`, including equality. With a positive finite benchmark cost, the same test requires the true expected cost of the sample order to be at most the benchmark cost multiplied by one plus `\epsilon`.

If the benchmark cost is zero, `D` equals `q^*` almost surely. Under the specified sampling law, `\widehat Q_N` then equals `q^*` almost surely, and the cost comparison holds with equality almost surely. The relative-regret ratio is undefined because both its numerator and denominator are zero. Probability bounds for meeting the tolerance concern the random demand history and have no role in determining admissible values of `q`.

## Optional experimental reference inputs

Exponential, normal, Pareto, scaled beta, and normal mixture laws are optional benchmark choices for `F`. The associated unit costs and sample sizes are experiment settings. General instances use the domains above.
