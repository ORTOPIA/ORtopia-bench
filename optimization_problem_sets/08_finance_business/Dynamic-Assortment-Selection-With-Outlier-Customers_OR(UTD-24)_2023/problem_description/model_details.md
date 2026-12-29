# Assortment decisions under contamination

## Information and decisions

Choose $S_t\subseteq[N]$, $|S_t|\le K$, using only past offers and purchases. Observations are $i_t\in S_t\cup\{0\}$, with zero for no purchase. A typical arrival chooses outcome $i$ with probability $v_i/(1+\sum_{j\in S_t}v_j)$, where $v_0=1$. Revenues $r_i$ are public and utilities $v_i$ are hidden. Both lie in $[0,1]$.

An adversary may use all previous outcomes, offers, types and outlier distributions to determine the next customer type and outlier distribution. It may introduce at most $\varepsilon T$ outliers, with $\varepsilon\le\overline\varepsilon$. The retailer observes the upper bound but no type labels.

## Revenue and regret

Write $R(S)=\sum_{i\in S}r_iv_i/(1+\sum_{j\in S}v_j)$ and $R^*=\max_{|S|\le K}R(S)$. The expected cumulative regret is $\mathbb E[\sum_{t=1}^T(R^*-R(S_t))]$ under the typical revenue model, including outlier periods.

## Decisions and evaluation by instance

The small and medium instances accept one fixed assortment for all periods. It may use public revenues and capacity. Utilities lie in the full interval from zero to one. The evaluator uses the private utility vector bound to the instance. The fixed offer is independent of purchase history. Its cumulative regret is the horizon times the difference between the best feasible and submitted expected typical revenues. Thus the objective is $T(\max_{|A|\le K}R(A)-R(S))$. A zero score applies only to the evaluated instance.

The large instance uses an initial block of single-product offers followed by a common assortment based on observed sales. Choose positive integer sample counts for each product with total below the horizon, and a confidence-radius tick between 1 and 4095. The evaluation minimizes a certified upper bound on cumulative regret over the specified hidden environments and allowable contamination.

The empirical instance uses one fixed brand maximizing expected revenue on the training counts. Cumulative regret is measured using the separate evaluation counts.
