# An average-cost inventory control band with capacity and adjustment limits

A manufacturer can expedite an incoming shipment to raise inventory or curtail deliveries to reduce it. Between interventions, inventory fluctuates as a Brownian motion. The manufacturer chooses three real levels $q,Q,S$ in advance. When inventory hits zero, it replenishes to $q$. When inventory hits $S$, it reduces stock to $Q$. The objective is to minimize the long-run average cost of holding stock and intervening. An optimal band attains the minimum over all admissible nonanticipating impulse policies subject to the same limits.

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

For a fixed feasible band, the cost $g=\operatorname{AC}(q,Q,S)$ is the same for every $x\ge0$. Let $Z$ denote mean inventory and let $\delta_0,\delta_S$ denote the recurring intervention frequencies at zero and $S$, respectively. The objective is $g=hZ+(K+kq)\delta_0+(L+\ell s)\delta_S$. The inventory and squared-inventory balances are $\mu+q\delta_0-s\delta_S=0$ and $\sigma^2+2\mu Z+q^2\delta_0+(Q^2-S^2)\delta_S=0$. The following two cases determine every term of the objective from the candidate band. In both cases $\beta=2\mu/\sigma^2$.

**Nonzero drift.** For either sign of $\mu\ne0$, set $C=e^{-\beta q}-1$ and $D=e^{-\beta S}-e^{-\beta Q}$. The Brownian generator $\Gamma f=(\sigma^2/2)f''+\mu f'$ vanishes on $f(x)=e^{-\beta x}$. The changes in $f$ at the lower and upper resets are $C$ and $-D$. Its bounded endpoint change divided by elapsed time tends to zero, giving $C\delta_0-D\delta_S=0$. Together with the inventory balances, this gives $\delta_0=\frac{\mu D}{sC-qD}$, $\delta_S=\frac{\mu C}{sC-qD}$, and $Z=\frac{(S^2-Q^2)C-q^2D}{2(sC-qD)}-\frac{\sigma^2}{2\mu}$. Thus the intervention cost per unit time is $\frac{\mu((L+\ell s)C+(K+kq)D)}{sC-qD}$. Strict convexity of $e^{-\beta x}$ gives the secant-slope ordering $C/q<D/s$ on $[0,q]$ and $[Q,S]$, so $sC-qD<0$ even when $q=Q$.

**Zero drift.** When $\mu=0$, the upward and downward flows agree at $a=q\delta_0=s\delta_S$. The squared-inventory balance gives $(2S-s-q)a=\sigma^2$, where $2S-s-q=S+Q-q\ge S>0$. Hence $a=\frac{\sigma^2}{2S-s-q}$, $\delta_0=a/q$, and $\delta_S=a/s$. Applying the generator to $f(x)=x^3$ gives $\Gamma f(x)=3\sigma^2x$. The resulting balance $3\sigma^2Z+q^3\delta_0+(Q^3-S^3)\delta_S=0$ gives $Z=\frac{3S^2-3Ss+s^2-q^2}{3(2S-s-q)}$. The increase and decrease costs per unit time are $((K/q)+k)a$ and $((L/s)+\ell)a$, respectively. Thus the common coefficient $\sigma_2$ in the two zero-drift intervention terms satisfies $\sigma_2=(2S-s-q)a=\sigma^2$ for every feasible band.

For each fixed band, the same $g$ is characterized by a relative value function $V\in C^2([0,S])$. It satisfies $\Gamma V(x)-hx+g=0$ for every $0\le x\le S$, with reset conditions $V(0)=V(q)-K-kq$ and $V(S)=V(Q)-L-\ell s$. The scalar $g=-\Gamma V(0)$ is unique, and $V$ is unique up to an additive constant.

## Characterization of an optimal band

The preceding domain and cost evaluate any candidate band. To determine an optimizer, write $\Delta=Q-q$, so $q=Q-\Delta$ and $S=Q+s$. The six real unknowns are $\lambda,\eta,\tau,s,\Delta,Q$, with $\lambda,\eta,\tau\ge0$, $s>0$, and $0\le\Delta<Q$. Impose $S\le M$, $q\le u$, and $s\le d$ together with $\lambda(S-M)=0$, $\eta(u-Q+\Delta)=0$, and $\tau(d-s)=0$. Each multiplier vanishes when its bound is slack and may also vanish when that bound is attained.

For $\mu\ne0$, the unique nonnegative solution on this domain satisfies the following three equations jointly. The factors $1-e^{\beta s}$ and $1-e^{-\beta s}$ are nonzero because $\beta s\ne0$.

1. The decrease magnitude satisfies $L-\tau d=-h\left(\frac{s^2(1+e^{\beta s})}{2\mu(1-e^{\beta s})}+\frac{s}{\beta\mu}\right)+\lambda\left(\frac{s}{1-e^{-\beta s}}-\frac{1}{\beta}\right)$.
2. The reset separation satisfies $k+\eta+\ell+\tau=-\frac{h\Delta}{\mu}+\left(\lambda+\frac{hs}{\mu}\right)\frac{e^{\beta\Delta}-1}{1-e^{-\beta s}}$.
3. The post-decrease level satisfies $K-\eta u=\frac{hqs e^{\beta s}}{\mu(1-e^{\beta s})}+\frac{h(\Delta^2-Q^2)}{2\mu}+\left(\lambda+\frac{hs}{\mu}\right)\frac{e^{\beta Q}-e^{\beta\Delta}}{\beta(1-e^{-\beta s})}-q(\ell+\tau+k+\eta)-\frac{\lambda q}{1-e^{-\beta s}}$.

At $\mu=0$, the optimality equations use the adjusted fixed terms $L-\tau d$ and $K-\eta u$, the adjusted proportional terms $\ell+\tau$ and $k+\eta$, and the same capacity multiplier $\lambda$. These substitutions give the following three equations on the same domain and with the same complementarity conditions. The objective charges each recurring intervention at its original rate.

1. The decrease magnitude satisfies $L-\tau d=\frac{hs^3}{6\sigma^2}+\frac{\lambda s}{2}$.
2. The reset separation satisfies $\ell+\tau+k+\eta=\frac{h(\Delta^2+\Delta s)}{\sigma^2}+\frac{\lambda\Delta}{s}$.
3. The post-decrease level satisfies $K-\eta u=\frac{h(Q^3-\Delta^3)}{3\sigma^2}+\frac{hs(Q^2-\Delta^2)}{2\sigma^2}-q(\ell+\tau+k+\eta)+\frac{\lambda(Q^2-\Delta^2)}{2s}$.

## Reading the solution

The three reported levels specify an implementable policy over the infinite time horizon. At zero stock, replenish to the lower reset level. At the upper trigger, reduce stock to the upper reset level. The initial reset is free and exempt from both adjustment limits. Charges and limits apply from the first subsequent intervention.

The reported policy cost is its long-run average holding and intervention cost per unit time. The solution gives a separate lower and upper bound on the minimum cost over all admissible policies. The absolute gap bounds how much more the reported policy can cost than that minimum, in the same cost-per-time units.

## Finite grid and original continuous model

In these instances the three control-band levels are restricted to a finite grid. The underlying Brownian motion, continuous time, intervention policy and long-run holding and intervention costs retain their original definitions. The small, medium and large tiers use 6, 23 and 105 grid levels. For each feasible band the occupation model calculates the frequencies of the two boundary interventions and chooses a minimum-cost grid band.

Each case’s `grid_solution.json` records the exact rational coordinates in `original_feasible_policy` and the corresponding long-run average cost in `original_policy_cost_interval`. The continuous model allows levels between the grid points. Its optimum interval and feasible reference policy are in the same case’s `continuous_solution.json`. The index `data_instances/reference_index.json` lists both optimum intervals and the cost difference bound for every instance.
