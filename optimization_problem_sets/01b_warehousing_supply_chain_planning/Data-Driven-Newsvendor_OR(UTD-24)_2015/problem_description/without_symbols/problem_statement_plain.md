# Single-period data-driven newsvendor under true expected cost

## Setting and information at ordering

A retailer orders one perishable product for a single sales period. Demand above the order quantity goes unmet and incurs a shortage cost per unit. Units left unsold at the end of the period are discarded and incur a leftover cost per unit. Both unit costs are fixed, finite, and strictly positive.

Sales-period demand may follow any real-valued distribution, including one that assigns positive probability to individual values or allows negative demand. At any real threshold, the true cumulative probability is the probability that sales-period demand is at or below that threshold.

Before ordering, the retailer knows the unit costs and observes a positive integer number of historical demand values. This history is the retailer’s only information about the true demand distribution. The history is one realization of a sample of mutually independent draws, each from the true demand distribution. The probability that all draws are at or below their respective thresholds is therefore the product of the corresponding cumulative probabilities. Every observed value is finite. Repeated values are kept as separate records, and negative values are retained. The retailer chooses the order after seeing the history and before sales-period demand is realized.

## Decision and objective

The only decision is the order quantity, which can be any finite nonnegative real number. An order quantity of zero means placing no order. The shortage charge is the shortage cost per unit multiplied by the amount by which demand exceeds the order quantity, with a zero charge when demand is at or below the order quantity. The leftover charge is the leftover cost per unit multiplied by the amount by which the order quantity exceeds demand, with a zero charge when the order quantity is at or below demand.

The objective is to choose a feasible order that minimizes the expected sum of the two charges under the true demand distribution.
