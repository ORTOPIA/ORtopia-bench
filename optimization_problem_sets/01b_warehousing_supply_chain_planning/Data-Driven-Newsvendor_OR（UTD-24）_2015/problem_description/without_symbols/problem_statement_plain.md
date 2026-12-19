# Single-period data-driven newsvendor under true expected cost

## Setting and information at ordering

A retailer orders one perishable product for a single sales period. Demand above the order quantity goes unmet and incurs a shortage cost per unit. Units left unsold at the end of the period are discarded and incur a leftover cost per unit. Both unit costs are fixed, finite, and strictly positive.

Sales-period demand may follow any real-valued distribution, including one that assigns positive probability to individual values or allows negative demand. At any real threshold, the true cumulative probability is the probability that sales-period demand is at or below that threshold.

Before ordering, the retailer knows the unit costs and observes a positive integer number of historical demand values. This history is the retailer’s only information about the true demand distribution. The history is one realization of a sample of mutually independent draws, each from the true demand distribution. The probability that all draws are at or below their respective thresholds is therefore the product of the corresponding cumulative probabilities. Every observed value is finite. Repeated values are kept as separate records, and negative values are retained. The retailer chooses the order after seeing the history and before sales-period demand is realized.

## Decision and objective

The only decision is the order quantity, which can be any finite nonnegative real number. An order quantity of zero means placing no order. The shortage charge is the shortage cost per unit multiplied by the amount by which demand exceeds the order quantity, with a zero charge when demand is at or below the order quantity. The leftover charge is the leftover cost per unit multiplied by the amount by which the order quantity exceeds demand, with a zero charge when the order quantity is at or below demand.

The objective is to choose a feasible order that minimizes the expected sum of the two charges under the true demand distribution. The expected cost is finite at every finite order exactly when the expected absolute value of demand is finite. If the expected absolute value of demand is infinite, the expected cost is positive infinity at every finite order.

## Known-law benchmark

When the true demand distribution is available for reference, divide the shortage cost per unit by the sum of the two unit costs to obtain the critical probability level. This level lies strictly between zero and one. The population critical quantile is the smallest threshold on the entire real line at which the true cumulative probability reaches or exceeds that level. This threshold is finite, and the cumulative probability there includes any probability mass at the threshold itself. The quantile is retained at its original value and is a feasible order exactly when it is nonnegative.

When expected cost is finite, it is convex as a function of the order quantity. At any finite quantity, the right derivative is the sum of the two unit costs multiplied by the probability that demand is at or below that quantity, minus the shortage cost per unit. The left derivative uses the probability that demand is strictly below that quantity in the same calculation. At the population critical quantile, the probability of demand strictly below the quantile is at most the critical probability level, and the probability of demand at or below the quantile is at least that level. The left derivative is therefore nonpositive and the right derivative is nonnegative. If the population critical quantile is feasible, it attains the minimum true expected cost and is the smallest feasible order that does so. If the quantile is negative and expected cost is finite, zero is the smallest feasible order that minimizes true expected cost.

## Sample-average approximation and evaluation

The paper’s sample-average approximation calculates the total charge for a candidate order using each observed demand value in turn, then takes the arithmetic mean of those charges. It chooses an order that minimizes this mean over the feasible order quantities.

At any real threshold, the empirical cumulative probability is the fraction of sample draws at or below the threshold. To compute it, assign one to each draw at or below the threshold and zero to each draw above it, then take the arithmetic mean. Once the history is observed, use the recorded value of each draw. Each record has equal weight, given by one divided by the number of records, and repeated values count separately.

The raw sample quantile is the smallest threshold on the entire real line at which the empirical cumulative probability reaches or exceeds the critical probability level. It is random before the history is observed. To find it in the observed history, sort the values in ascending order, number the ranks starting at one, and give each repeated observation its own rank. Multiply the number of observations by the critical probability level and take the smallest integer at least as large as that product. The observation at that rank is the raw sample quantile. If it is nonnegative, it is the smallest feasible order that minimizes the sample-average cost. If it is negative, its raw value is retained and zero is the smallest feasible order that minimizes the sample-average cost.

The regret comparison applies when both raw quantiles are feasible orders and both have finite true expected costs. Regret is the true expected cost of the raw sample quantile minus the true expected cost of the population critical quantile. When the population critical quantile has strictly positive true expected cost, relative regret is regret divided by that cost. For a finite, strictly positive tolerance, relative regret meets the tolerance when it is at most that tolerance. On this domain, the same requirement is that the true expected cost of the raw sample quantile be at most the true expected cost of the population critical quantile multiplied by one plus the tolerance.

If the population critical quantile has zero true expected cost, demand equals that quantile with probability one. Under the specified sampling law, the raw sample quantile then also equals it with probability one. The cost comparison holds with equality with probability one, and the relative regret ratio is undefined because both its numerator and denominator are zero. The paper’s probability bounds for meeting the relative-regret tolerance concern the randomness of the demand history.
