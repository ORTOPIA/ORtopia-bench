# Routing and service completions

Start empty. Independently arriving Poisson streams have rates $\lambda_i$. Server $j$ has exponential service rate $\mu_j$. Payoffs have unknown means $\theta_{ij}$ and become observable on completion. All routing decisions depend only on the observed past.

## Evaluation

By time $t>0$ the completion counts $D_{ij}(t)$ give an expected rate of $\sum_{ij}\theta_{ij}\mathbb E[D_{ij}(t)]/t$. For each type $i$, $t\lambda_i-\sum_j\mathbb E[D_{ij}(t)]$ must converge to a finite limit. For each server $j$, $\sum_i\mathbb E[D_{ij}(t)]\le t(\mu_j-\varepsilon)$ for every $t\ge0$.

For long-run flows $x_{ij}\ge0$ require $\sum_jx_{ij}=\lambda_i$ and $\sum_ix_{ij}\le\mu_j-\varepsilon$. The reward rate is $\sum_{ij}\theta_{ij}x_{ij}$. With fixed initial assignments the type-specific queue limits used for small and empirical instances are $\sum_jx_{ij}/(\mu_j-\sum_hx_{hj})$.

## Decisions and evaluation by instance

In the small and empirical instances, use adaptive first-come, first-served routing with assignments fixed at arrival and an exploration fraction that tends to zero. Give the limiting route flows or the queue limits that identify them. The empirical instance also requires the queue limits and a time-40 service record. The medium instance has one customer type and uses the same routing family with limiting flows or probabilities. All three evaluate the long-run rate using the limiting flows. Routing decisions cannot use the true payoff means.

Decode the single-class medium network directly from `server_profile`. The seed is for sampling. Number servers from zero. Start each capacity at `ordinary_units` and overwrite the first entries in order with `hub_units`. Divide each count by `rate_denominator` to obtain the available routing capacity. Add epsilon to recover the service rate. Subtract `unused_units` from the sum of the counts and divide by the same denominator to check the arrival rate. For scoring, add `reward_rotation` to the server index, reduce modulo the server count, add one, and divide by one plus the server count to obtain the Bernoulli reward mean.

One online implementation of the small and medium limiting flows marks each arrival with probabilities equal to the submitted route rates divided by its class arrival rate. With probability one divided by one plus the arrival time, explore instead by marking in proportion to the available server capacities. Keep assignments fixed and serve in arrival order. Both distributions respect capacity, and the exploration fraction tends to zero. The checker verifies the limiting flows and reward rate. The submitted rates alone cannot establish what data the solver accessed.

The large instance starts empty with two servers. Choose the pairing seed, required observations per route and pilot duration. Routing is uniform during the pilot. Subsequently, equal-rate customer types are paired under the specified seed. Each pair uses the matching with more observed successes on the required completed services, retaining the original matching on ties and uniform routing if observations are insufficient. Maximize the certified lower bound on expected completion reward per unit time over the stated measurement period.
