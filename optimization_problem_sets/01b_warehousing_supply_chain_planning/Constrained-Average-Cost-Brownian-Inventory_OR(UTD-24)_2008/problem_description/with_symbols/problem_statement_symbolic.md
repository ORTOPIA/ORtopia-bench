# An average-cost inventory control band with capacity and adjustment limits

A manufacturer can expedite an incoming shipment to raise inventory or curtail deliveries to reduce it. Between interventions, inventory fluctuates as a Brownian motion. The manufacturer chooses three real levels $q,Q,S$ in advance. When inventory hits zero, it replenishes to $q$. When inventory hits $S$, it reduces stock to $Q$. The objective is to minimize the long-run average cost of holding stock and intervening.

## Data and feasible bands

All inputs are finite. Storage capacity $M$, the maximum recurring increase $u$, and the maximum recurring decrease magnitude $d$ are strictly positive and may have any relative ordering. Uncontrolled inventory has drift $\mu\in\mathbb R$ and variance per unit time $\sigma^2>0$. An increase incurs a fixed charge $K>0$ and a per-unit charge $k\ge0$. A decrease incurs a fixed charge $L>0$ and a per-unit charge $\ell\ge0$. Holding one unit of inventory for one unit of time costs $h>0$.

Minimize $\operatorname{AC}(q,Q,S)$ over real triples satisfying $0<q\le Q<S\le M$, $q\le u$, and $s=S-Q\le d$. Here $q$ is the amount added at the lower trigger and $s>0$ is the amount removed at the upper trigger. Both resets send inventory strictly inside the band. The reset levels may coincide at $q=Q$, and the upper trigger may equal capacity at $S=M$.

## Information and operation of the band

On the continuous path space $\Omega=C([0,\infty),\mathbb R)$, write $X_t(\omega)=\omega(t)$ and $\mathcal F=\sigma(X_t:t\ge0)$. For each real starting state $x$, the law $\mathbb P_x$ makes $X$ a Brownian motion starting at $x$, with independent increments, drift $\mu$, and variance per unit time $\sigma^2$. Write $\mathbb E_x$ for expectation under this law. By time $t$ the manufacturer has observed the history represented by $\mathcal F_t=\sigma(X_r:0\le r\le t)$. An impulse policy $\varphi=\{(T_n,\xi_n):n\ge0\}$ acts at discrete stopping times of this filtration. Each signed adjustment $\xi_n$ is measurable with respect to the pre-intervention information $\mathcal F_{T_n-}$.

Controlled inventory is $Z_t=X_t+\sum_{\{n\ge0:T_n\le t\}}\xi_n$, with right-continuous paths and left limits at positive times. The latest intervention index by time $t$ is $N(t)=\sup\{n\ge0:T_n\le t\}$. Membership in the policy space $\mathcal P$ requires that, for every $x\ge0$, inventory stay in $[0,M]$ simultaneously for all $t>0$ with probability one under $\mathbb P_x$. The adjustment limits also require $-d\le\xi_i\le u$ for every $i\ge1$.

At $T_0=0$, set $\xi_0=q-X_0$ if $X_0\le0$, $\xi_0=0$ if $0<X_0<S$, and $\xi_0=Q-X_0$ if $X_0\ge S$. This initial adjustment is exempt from both the intervention charges and the adjustment limits, including when $X_0>M$.

For each $n\ge1$, start from the inventory just after the preceding intervention and follow the subsequent Brownian increment. The next intervention occurs at $T_n=\inf\{t>T_{n-1}:Z(T_{n-1})+X_t-X_{T_{n-1}}\in\{0,S\}\}$. The level that hits the boundary is the left limit $Z(T_n^-)$. At zero the manufacturer adds $\xi_n=q$, leaving $Z(T_n)=q$. At $S$ it applies $\xi_n=-s$, leaving $Z(T_n)=Q$.

## Long-run cost

The holding cost rate at time $t$ is $hZ_t$. The charge for a recurring impulse is $\phi(\xi)=K+k\xi$ for $\xi>0$, $\phi(0)=0$, and $\phi(\xi)=L-\ell\xi$ for $\xi<0$. For every $x\ge0$, the intervention-time criterion is $\operatorname{AC}(x,\varphi)=\limsup_{n\to\infty}\mathbb E_x[\frac{\int_0^{T_n}hZ_t\,dt+\sum_{i=1}^n\phi(\xi_i)}{T_n}]$. Each path's accumulated cost is divided by its own elapsed time before taking the expectation. At a deterministic horizon $T>0$, the corresponding expression is $\operatorname{AC}(x,\varphi)=\limsup_{T\to\infty}\frac{1}{T}\mathbb E_x[\int_0^T hZ_t\,dt+\sum_{i=1}^{N(T)}\phi(\xi_i)]$.
