# Nonparametric minimax regret for dynamic pricing

A seller starts with $x>0$ units of one product and can change its price throughout the selling season $[0,T]$. Both $x$ and $T>0$ are finite real numbers. Inventory may be nonintegral, although sales occur in whole units. Sales end at $T$, and unsold stock has zero salvage value. The seller knows the class of possible demand functions and continuously observes realized demand. The true function is unknown to the seller. Each price therefore affects both the revenue from a sale and the rate at which the seller observes new demand.

## Prices and demand

At every time, the seller may post a price in $[\underline p,\bar p]\cup\{p_\infty\}$. The ordinary price interval has endpoints $0<\underline p<\bar p<\infty$, and $p_\infty$ is a single known shutoff price. The demand class $\mathcal L=\mathcal L(M,\underline K,\bar K,m)$ consists of all functions satisfying the conditions below. Its four constants are finite and strictly positive, with $\underline K\le\bar K$. The price data and constants must jointly admit at least one such function.

Each demand function $\lambda:\mathbb R_+\to\mathbb R_+$ gives a nonnegative demand rate that is non-increasing in price. Its inverse demand function $\gamma$ recovers the price from the rate, so $\gamma(\lambda(p))=p$ at every ordinary price $p$. For a rate $l$ in the domain of inverse demand, the revenue per unit time is $r(l):=l\gamma(l)$. Thus $r(\lambda(p))=p\lambda(p)$ at every ordinary price. Revenue rate is concave in demand rate. For any two rates in its domain and any weight in $[0,1]$, the revenue rate at their weighted average is at least the weighted average of their revenue rates, using the same weights.

For every ordinary price $p$, the demand rate satisfies $|\lambda(p)|\le M$. For all $p,p'\in[\underline p,\bar p]$, the change in demand satisfies $|\lambda(p)-\lambda(p')|\le\bar K|p-p'|$. The corresponding restriction on inverse demand is $|\gamma(l)-\gamma(l')|\le\underline K^{-1}|l-l'|$ for all $l,l'\in[\lambda(\bar p),\lambda(\underline p)]$. Each function must also yield a revenue rate of at least $m$ at some ordinary price, so $\max_{p\in[\underline p,\bar p]}p\lambda(p)\ge m$.

If $p_\infty$ is finite, it is strictly positive, and every function satisfies $\lambda(p_\infty)=0$ and $r(\lambda(p_\infty))=0$. If $p_\infty=\infty$, the shutoff revenue rate is defined by $r(\lambda(p_\infty)):=\lim_{p\to\infty}r(\lambda(p))=0$. Demand is also zero at shutoff.

## Pricing policy and realized sales

The seller chooses one policy $\pi$ to use under every $\lambda\in\mathcal L$. At each $t\in[0,T]$, given the time and known inputs, the posted price $p(t)$ may depend only on the history of prices $p(s)$ and observed cumulative demand $D(s)$ for $0\le s<t$. It must be measurable with respect to that history, which is empty at time zero. Under every $\lambda$, the induced price path is right-continuous at every time before $T$ and has a left limit at every positive time through $T$.

The current price sets the demand intensity $\lambda_t=\lambda(p(t))$. Let $N(\cdot)$ be a unit-rate Poisson process starting at zero. On its own time scale, increments over disjoint intervals are independent. The count over an interval of positive length is Poisson with mean equal to that length, and zero elapsed time gives zero arrivals. Accumulated intensity determines how far this process advances. At every $t\in[0,T]$, the observed count is $D(t)=N^\pi(t)=N(\int_0^t\lambda(p(s))\,ds)$.

The admissible class $\mathcal P$ consists of policies with these information and path properties that satisfy two requirements under every $\lambda\in\mathcal L$. Every posted price must lie in $[\underline p,\bar p]\cup\{p_\infty\}$, and total realized sales must satisfy $\int_0^T dN^\pi(s)\le x$ with probability one under the law induced by that policy and demand function. Each sale earns the price posted at its occurrence, so expected revenue under the same law is $J^\pi(x,T;\lambda):=\mathbb E[\int_0^T p(s)\,dN^\pi(s)]$.

## Benchmark and worst-case regret

For each fixed $\lambda\in\mathcal L$, a deterministic benchmark knows $\lambda$ at time zero and faces the same stock and horizon. It chooses a deterministic path $p(\cdot)$ with $p(s)\in[\underline p,\bar p]\cup\{p_\infty\}$ at every $s\in[0,T]$. Its inventory constraint is on accumulated demand at the posted rates, $\int_0^T\lambda(p(s))\,ds\le x$. Its value $J^D(x,T\mid\lambda)$ is the supremum of $\int_0^T r(\lambda(p(s)))\,ds$ over all such paths.

For a policy $\pi$ and a demand function $\lambda$, relative regret is the fraction of benchmark revenue lost, $\mathcal R^\pi(x,T;\lambda)=1-J^\pi(x,T;\lambda)/J^D(x,T\mid\lambda)$. Both revenues use the same $\lambda$. Once the seller fixes its policy, nature chooses a single demand function for the entire season. The worst case takes the supremum over the whole class without assigning prior probabilities to its members. The seller seeks $\inf_{\pi\in\mathcal P}\sup_{\lambda\in\mathcal L}\mathcal R^\pi(x,T;\lambda)$. The infimum and supremum allow values that are only approached.
