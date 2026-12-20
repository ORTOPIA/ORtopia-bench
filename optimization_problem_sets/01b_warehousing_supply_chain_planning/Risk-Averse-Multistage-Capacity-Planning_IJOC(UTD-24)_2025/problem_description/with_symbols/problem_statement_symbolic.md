# Risk-averse multistage capacity planning under uncertain demand

A service provider must meet demand at $N$ customer sites using capacity at $M$ facilities over $T$ periods, where $N$, $M$ and $T$ are positive integers. In each period, the provider observes demand at every site, then decides how many resource units to acquire at each facility and how to allocate service. A new unit can serve customers immediately and remains available in later periods. The provider seeks a policy that accounts for both average costs and the risk of high costs in each period.

## Demand histories and information

Write $[k]=\{1,\ldots,k\}$. Demand in period $t\in[T]$ is a vector $\bm d_t\in\mathbb R_+^N$. The first demand is deterministic. The subsequent demands have a known finite discrete joint distribution $P$ that permits dependence across periods and sites. Each node $n$ of the scenario tree $\mathcal T$ represents the demand history through period $t_n$, including the current realization $\bm d_n$. Scenarios with the same observed history share a node and its decisions. Equal current demands following different histories can lead to different decisions.

The period sets are $\mathcal T_t=\{n\in\mathcal T:t_n=t\}$. The root is the sole node in $\mathcal T_1=\{1\}$, and the leaves are exactly $\mathcal L=\mathcal T_T$. Each nonroot node $n$ has one parent $a(n)$ in the preceding period. The children $\mathcal C(n)$ of a nonleaf represent distinct next-period demand vectors after the same history. The path $\mathcal P(1)$ contains just the root, and $\mathcal P(n)$ extends its parent's path by $n$. Each root-to-leaf path is a complete scenario. On the space $(\Xi,\mathcal F,P)$ of complete scenarios, grouping paths by their common demand history through $t$ generates the information $\mathcal F_t$, with $\mathcal F_1=\{\varnothing,\Xi\}$ and $\mathcal F_T=\mathcal F$. A period cost in $\mathcal Z_t$ has one value per such history.

The leaf probabilities lie in $[0,1]$ and sum to one. At a leaf, $p_n$ is its scenario probability. At each nonleaf, $p_n=\sum_{m\in\mathcal C(n)}p_m$ is the unconditional probability of its history. Thus $p_1=1$ and $\sum_{n\in\mathcal T_t}p_n=1$ in every period. For a parent with $p_n>0$, the conditional probability of child $m$ is $p_m/p_n$. A zero-probability parent has only zero-probability children. The extensive form uses unconditional masses and enforces the applicable constraints at every supplied node, including those with zero probability.

## Capacity, service and period cost

After observing $\bm d_n$, the provider chooses acquisitions $\bm x_n\in\mathbb Z_+^M$ and allocations $\bm y_n\in\mathbb R_+^{MN\times1}$ using the entire history through $n$. Each acquisition component counts new units at one facility. Each allocation component gives the amount of one site's demand served by one facility. Holdings at $n$ are $\sum_{m\in\mathcal P(n)}\bm x_m$, summed facility by facility. They equal $\bm x_1$ at the root and accumulate the current acquisitions on top of the parent's holdings at every other node.

In period $t$, facility $i\in[M]$ pays $f_{ti}$ per unit held, can serve $h_{ti}$ units of demand per resource unit, and incurs cost $c_{tij}$ per unit of service to site $j\in[N]$. These data are common to all histories in the period. The capacity $h_{ti}$ is finite and strictly positive. The rates $f_{ti}$ and $c_{tij}$ are finite real numbers of either sign. Along a history, the full period cost is $g_t(\bm x_{1:t},\bm y_t)=\bm f_t^{\mathsf T}\sum_{\tau=1}^t\bm x_\tau+\bm c_t^{\mathsf T}\bm y_t$. It charges current maintenance rates on all holdings, including new units, and current service rates on the allocation in that period.

The allocation and service-cost vectors and the columns of both constraint matrices use the same facility–site order, first by facility and then by site. Two requirements apply at every node $n$.

- **Demand balance.** In column $(i,j)$, the $N$-row matrix $\bm A_t$ has a one in site row $j$ and zeros elsewhere. The equality $\bm A_{t_n}\bm y_n=\bm d_n$ requires the service from all facilities to each site to equal its realized demand, including when that demand is zero.
- **Facility capacity.** In column $(i,j)$, the $M$-row matrix $\bm B_t$ has $1/h_{ti}$ in facility row $i$ and zeros elsewhere. The inequality $\bm B_{t_n}\bm y_n\le\sum_{m\in\mathcal P(n)}\bm x_m$ applies componentwise. Each facility's total service across all sites, divided by its current capacity per unit, must fit within its accumulated units.

## Conditional risk and objective

Each period $t=2,\ldots,T$ has a fixed risk weight $\lambda_t\in[0,1]$ and confidence level $\alpha_t\in(0,1)$, including when $\lambda_t=0$. For a given operating policy, the multiperiod risk function $\mathbb F$ counts the full root cost $g_1$. For each later period, first evaluate its cost $g_t$ at each positive-probability prior history $H$ using the one-step measure $\rho_t^{\bm d_{[t-1]}}(g_t)$. This gives weight $1-\lambda_t$ to the conditional mean and $\lambda_t$ to conditional value-at-risk (CVaR), both under the conditional child probabilities at $H$. Then average these risk values using the unconditional probabilities of the prior histories and add that period's result to the objective.

At $H$, conditional CVaR is $\inf_{\eta_t\in\mathbb R}\{\eta_t+\mathbb E[[g_t-\eta_t]_+\mid H]/(1-\alpha_t)\}$, where $[a]_+=\max\{a,0\}$.

The provider chooses a free threshold $\eta_n\in\mathbb R$ at every nonleaf, using the history through $n$ before observing the next demand. All children share this threshold. At each nonroot node $n$, after observing its demand, the provider chooses a separate continuous excess $u_n\ge0$ subject to $u_n+\eta_{a(n)}\ge\bm f_{t_n}^{\mathsf T}\sum_{m\in\mathcal P(n)}\bm x_m+\bm c_{t_n}^{\mathsf T}\bm y_n$. The excess must cover any amount by which the child's **full period cost** exceeds its parent's threshold. It may exceed this lower bound without an objective charge when its probability-weighted coefficient is zero.

The provider minimizes the sum of the following contributions over all these decisions, with objective value denoted by $z_R^{MS}$.

- At every node $n\in\mathcal T$, include $p_n(\tilde{\bm f}_n^{\mathsf T}\sum_{m\in\mathcal P(n)}\bm x_m+\tilde{\bm c}_n^{\mathsf T}\bm y_n)$. At the root, $\tilde{\bm f}_1=\bm f_1$ and $\tilde{\bm c}_1=\bm c_1$. At every nonroot, multiply both current rate vectors $\bm f_{t_n}$ and $\bm c_{t_n}$ by $1-\lambda_{t_n}$ to obtain their respective node coefficients.
- At each nonleaf, include $p_n\tilde\lambda_n\eta_n$, where $\tilde\lambda_n=\lambda_{t_n+1}$ is the **next** period's risk weight. At a leaf, $\tilde\lambda_n=0$ and the threshold sum omits that node.
- At each nonroot, include $p_n\tilde\alpha_n u_n$, where $\tilde\alpha_n=\lambda_{t_n}/(1-\alpha_{t_n})$ uses the **current** period's parameters. At the root, $\tilde\alpha_1=0$ and the excess sum omits that node.

A period with $\lambda_t=1$ uses conditional CVaR alone. If all risk weights are zero, the provider minimizes expected total cost. For $T=1$, the root is also a leaf, the threshold and excess index sets are empty, and the objective consists of the full root cost.
