# Single-period data-driven newsvendor under true expected cost

## Setting and information at ordering

A retailer orders one perishable product for a single sales period. Demand above the order quantity goes unmet, at a cost of $b$ per unit. Units left unsold at the end of the period are discarded, at a cost of $h$ per unit. Both $b$ and $h$ are fixed, finite, and strictly positive.

Sales-period demand $D$ has true cumulative distribution function $F$, with $F(q)=\Pr(D\leq q)$ at every real threshold $q$. The demand law may be any real-valued law, including one with atoms or negative values. Before ordering, the retailer knows the costs and observes the history $(d^1,\ldots,d^N)$, which is the only information available about $F$. Here $N$ is a positive integer and the history is one realization of the sample $(D^1,\ldots,D^N)$. For $k=1,\ldots,N$, the draws $D^k$ are mutually independent and each has cdf $F$, so the joint probability that all draws are at or below their respective thresholds is the product of the corresponding cdf values. Each $d^k$ is a finite real number. Repeated values retain their separate indices, and negative values are retained. The retailer chooses the order after observing the history and before $D$ is realized.

## Decision and objective

The only decision is a finite real order quantity $q$ subject to $q\geq 0$. Zero represents placing no order. The objective is to minimize $C(q)=E[b(D-q)^+ + h(q-D)^+]$ over these orders, where $x^+=\max(0,x)$. The two terms charge for unmet demand and unsold units, respectively. The expectation is taken over $D$ under the true law $F$.
