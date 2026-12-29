# Population staffing with optimal dynamic service allocation

Choose staffing before arrivals are observed. During the shift, assign service using only the history observed so far. Minimize staffing cost plus expected abandonment cost under the arrival law of the selected instance.

A call center serves $m$ customer classes through $r$ pools of agents. Each class has a dedicated waiting queue of unlimited capacity. The manager knows the joint law of arrival intensities and the other operating primitives. Before observing demand for the segment $[0,T]$, the manager chooses a deterministic staffing vector $b=(b_1,\ldots,b_r)\in\mathbb R_+^r$. The nonnegative real staffing level $b_k$ stays fixed for the entire segment. Given $b$, the manager chooses a dynamic service allocation policy that can respond to information as the segment unfolds.

## Operating data

The class and pool counts $m$ and $r$ are positive integers, and the segment duration $T$ is finite and nonnegative. Each activity $j=1,\ldots,\ell$ pairs one class $i(j)\in\{1,\ldots,m\}$ with one pool $k(j)\in\{1,\ldots,r\}$. The activity count $\ell$ is a finite nonnegative integer. A class or pool may have no associated activities. Service times for activity $j$ are exponential with finite rate $\mu_j>0$ and mean $1/\mu_j$. Service times are mutually independent and independent of the arrival processes. A class-$i$ customer has an exponential patience time $\tau$ with finite rate $\gamma_i>0$ and mean $1/\gamma_i$. Patience times are independent across customers and independent of service times and arrivals. A customer abandons when accumulated time in queue reaches $\tau$. Time spent in service does not contribute to that accumulation.

The pool incidence matrix $A\in\mathbb R^{r\times\ell}$ has $A_{kj}=1$ when $k=k(j)$ and zero otherwise. The class incidence matrix $B\in\mathbb R^{m\times\ell}$ has $B_{ij}=1$ when $i=i(j)$ and zero otherwise. The service rate matrix $R\in\mathbb R^{m\times\ell}$ has $R_{ij}=\mu_j$ when $i=i(j)$ and zero otherwise. The abandonment rate matrix is $\Gamma=\operatorname{diag}(\gamma_1,\ldots,\gamma_m)$, with all off-diagonal entries zero. The cost vectors $c=(c_1,\ldots,c_r)$ and $p=(p_1,\ldots,p_m)$ have finite real entries. Each $c_k$ is the cost of employing one pool-$k$ agent for the whole segment, and each $p_i$ is the cost per class-$i$ abandonment.

The joint intensity process $\Lambda(t)=(\Lambda_1(t),\ldots,\Lambda_m(t))$ has nonnegative continuous sample paths and satisfies $\mathbb E[\int_0^T\Lambda_i(s)\,ds]<\infty$ for every class $i$. Its law can include dependence across classes and times. For every class $i$ and clock type $d\in\{1,2,3\}$, $N_i^{(d)}$ is a unit-rate Poisson process on internal time $u\in[0,\infty)$, starting at zero. The clocks are mutually independent and jointly independent of $\Lambda$. For every $i$ and $t\in[0,T]$, the cumulative arrivals are $F_i(t)=N_i^{(1)}(\int_0^t\Lambda_i(s)\,ds)$. Given $\Lambda$, for almost every intensity path under its law, the class arrival processes are conditionally independent, with conditional mean arrival count $\int_0^t\Lambda_i(s)\,ds$ for class $i$ through time $t$.

## Dynamic service allocation and admissibility

For fixed $b$, the control $X$ is a stochastic process with $X(t)=(X_1(t),\ldots,X_\ell(t))\in\mathbb R_+^\ell$ for every $t\in[0,T]$. The real-valued component $X_j(t)$ is the amount of staffing assigned to activity $j$. The sample paths are right-continuous with left limits and are Lebesgue-integrable over the segment. Let $Z_i(t)$ be the total number of class-$i$ customers present, including those in service, and let $Q_i(t)$ be the amount waiting for service. The instantaneous class-$i$ service completion rate is $(RX(t))_i=\sum_{j:i(j)=i}\mu_jX_j(t)$, and the instantaneous abandonment rate is $\gamma_iQ_i(t)$. For every $i$ and $t\in[0,T]$, the cumulative service completions and abandonments are $S_i(t)=N_i^{(2)}(\int_0^t(RX(s))_i\,ds)$ and $H_i(t)=N_i^{(3)}(\int_0^t\gamma_iQ_i(s)\,ds)$, respectively.

The control is adapted to $\mathcal F_t=\sigma\{\Lambda_i(s),F_i(s),S_i(s),H_i(s):0\le s\le t,\ i=1,\ldots,m\}$. At each $t$, $X(t)$ must be $\mathcal F_t$-measurable, so the allocation can use arrival intensities and the histories of all three event counts through the current time.

The admissible set $\mathcal X(b)$ consists of controls with these path and information properties for which there exist $\mathbb R_+^m$-valued processes $Z$ and $Q$ satisfying the following conditions jointly for every $t\in[0,T]$. The state pair is almost surely unique for a given admissible control.

- For each pool $k$, the total allocation to its activities is at most its staffing level. This is $AX(t)\le b$ componentwise, allowing unused capacity.
- For each class $i$, the waiting amount equals the number present less the amount in service. This is $Q(t)=Z(t)-BX(t)\ge 0$ componentwise.
- For each class $i$, the headcount equals cumulative arrivals less cumulative completions and abandonments, so $Z_i(t)=F_i(t)-S_i(t)-H_i(t)\ge 0$.

Initially, all class populations, queue sizes, activity allocations, integrated intensities and event counts are zero.

## Objective

For every admissible pair $(b,X)$, the cost is $\mathcal J(b,X)=c\cdot b+\sum_{i=1}^m p_i\,\mathbb E[H_i(T)]$. The scalar product $c\cdot b$ charges for each pool's staffing once for the whole segment. The second term weights the expected number of abandonments in each class by its per-abandonment cost. The expectation is under the population law of the operated segment with the chosen policy.

For each fixed $b$, the manager takes the infimum over admissible policies, giving $\mathcal V(b)=\inf_{X\in\mathcal X(b)}\mathcal J(b,X)$. The staffing problem then takes $\inf_{b\in\mathbb R_+^r}\mathcal V(b)$.

## Submitting a staffing policy

Set `case_id` to the input’s `id`. Choose a nonnegative real staffing level per pool before observing demand. Activities are numbered from 1 in input order. The template represents a rule for every possible current population vector. For each class, give strictly increasing integer thresholds starting at zero. Each threshold starts a cell ending just before the next threshold. The final cell is unbounded. For each combination of cells, list one nonnegative reservation per activity, in lexicographic order of the cell indices with the last class varying fastest. Check each class total against its cell minimum and each pool total against staffing. These constraints apply even to unvisited cells.

At each event use the row for the current population. If `fill_residual` is true, assign remaining customers and staff in `priority` order, a permutation of the activity IDs. Otherwise allow idle capacity. A pure priority policy uses `rule` equal to `greedy_priority` with only `staffing` and `priority`. Neither representation can look ahead. These are supported submission formats for the continuous-time model.

The checker draws a joint arrival-rate path with probability proportional to its weight, interpolates the rates linearly between knots and simulates arrivals, service and abandonment from the empty state. It independently evaluates the policy on 384 paths, reporting the mean staffing-plus-abandonment cost and a 99% confidence interval. The registered bounds concern the population expectation. A sample mean alone cannot establish a bound improvement or optimality.

The earlier certificate format remains supported. In that format submit the generated solution containing `heldout` together with `policy.npz`, `policy_meta.json`, `dispatch_matrix.npz`, `audit.json` and `runtime.json`. For one JSON file place their Base64 contents under `attachments_base64` with those exact filenames as keys.
