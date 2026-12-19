# Single-period data-driven newsvendor under true expected cost

## Setting and information at ordering

A retailer orders one perishable product for a single sales period. Demand above the order quantity goes unmet, at a cost of $b$ per unit. Units left unsold at the end of the period are discarded, at a cost of $h$ per unit. Both $b$ and $h$ are fixed, finite, and strictly positive.

Sales-period demand $D$ has true cumulative distribution function $F$, with $F(q)=\Pr(D\leq q)$ at every real threshold $q$. The demand law may be any real-valued law, including one with atoms or negative values. Before ordering, the retailer knows the costs and observes the history $(d^1,\ldots,d^N)$, which is the only information available about $F$. Here $N$ is a positive integer and the history is one realization of the sample $(D^1,\ldots,D^N)$. For $k=1,\ldots,N$, the draws $D^k$ are mutually independent and each has cdf $F$, so the joint probability that all draws are at or below their respective thresholds is the product of the corresponding cdf values. Each $d^k$ is a finite real number. Repeated values retain their separate indices, and negative values are retained. The retailer chooses the order after observing the history and before $D$ is realized.

## Decision and objective

The only decision is a finite real order quantity $q$ subject to $q\geq 0$. Zero represents placing no order. The objective is to minimize $C(q)=E[b(D-q)^+ + h(q-D)^+]$ over these orders, where $x^+=\max(0,x)$. The two terms charge for unmet demand and unsold units, respectively. The expectation is taken over $D$ under the true law $F$. It is finite at every finite order exactly when $E|D|$ is finite. If $E|D|$ is infinite, $C(q)$ is positive infinity at every finite order.

## Known-law benchmark

When $F$ is available for reference, the population critical quantile is $q^*=\inf\{q:F(q)\geq b/(b+h)\}$. The critical fractile $b/(b+h)$ is strictly between zero and one. The infimum ranges over all real thresholds and gives the finite, leftmost threshold where the cdf reaches or exceeds the fractile. A mass at the threshold is included in $F(q^*)$. The raw $q^*$ is retained and is feasible as an order exactly when $q^*\geq 0$.

When the cost is finite, $C$ is convex. Its right derivative is $\partial_{+}C(q)=-b+(b+h)F(q)$, and its left derivative is $\partial_{-}C(q)=-b+(b+h)\Pr(D<q)$. At $q^*$, the probabilities satisfy $\Pr(D<q^*)\leq b/(b+h)\leq F(q^*)$. Thus the left derivative is nonpositive and the right derivative is nonnegative there. If $q^*$ is feasible, it is the smallest feasible minimizer and $C(q^*)=\min_{q\geq 0}C(q)$. If $q^*<0$ and the cost is finite, zero is the smallest feasible minimizer.

## Sample-average approximation and evaluation

The paper's sample-average approximation minimizes $\widehat C_N(q)=\frac{1}{N}\sum_{k=1}^N[b(d^k-q)^+ + h(q-d^k)^+]$ over $q\geq 0$. Its empirical cdf is $\widehat F_N(q)=\frac{1}{N}\sum_{k=1}^N\mathbf{1}_{[D^k\leq q]}$. Each indicator is one if its draw is at or below $q$ and zero otherwise. After observation, each $D^k$ in this calculation is replaced by $d^k$. Each indexed observation contributes weight $1/N$, including when values coincide.

The raw sample quantile is $\widehat Q_N=\inf\{q:\widehat F_N(q)\geq b/(b+h)\}$, with the infimum over all real thresholds. It is random before the history is observed. In the observed history it is the value at the smallest integer rank at least as large as $Nb/(b+h)$, with values sorted in ascending order, ranks starting at one, and ties counted separately. If $\widehat Q_N\geq 0$, it is the smallest feasible minimizer of $\widehat C_N$. If $\widehat Q_N<0$, the raw statistic is retained and zero is the smallest feasible minimizer of $\widehat C_N$.

The regret comparison uses both raw quantiles when they are feasible and their true expected costs are finite. Regret is $C(\widehat Q_N)-C(q^*)$. When $C(q^*)>0$, relative regret is $\frac{C(\widehat Q_N)-C(q^*)}{C(q^*)}$. For a finite tolerance $\epsilon>0$, the ratio meets the tolerance when it is at most $\epsilon$. This is equivalent to $C(\widehat Q_N)\leq(1+\epsilon)C(q^*)$ on that domain. If $C(q^*)=0$, then $D=q^*$ almost surely and the sampling law gives $\widehat Q_N=q^*$ almost surely. The cost comparison then holds with equality almost surely, and the ratio is undefined because both its numerator and denominator are zero. The paper's probability bounds for meeting the relative-regret tolerance concern the randomness of the demand history.
