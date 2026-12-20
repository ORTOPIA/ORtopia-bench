# Customer Inventory Replenishment and Direct-Delivery Trip Planning Problem

A supplier manages one product at multiple customers. Each route starts at the plant, visits one customer and returns to the plant. A homogeneous vehicle may make several trips per day. Each load must respect vehicle capacity. Routes must meet delivery windows, travel-time, driver-hour and daily workload limits. Itineraries last less than a day and all drivers and vehicles are available again at the start of each day.

Customers $n=1,\ldots,N$ have capacities $C_n$ and round-trip durations $t_n$. The $M$ vehicles each have capacity $C_V$ and daily workload limit $T$. Daily demand vectors $U$ are iid with known joint discrete law $F$ and marginal masses $f_n$. Choose a feasible itinerary $a\in\mathcal A(x)$ after observing discrete inventory $x\in\mathcal X\subseteq\prod_n[0,C_n]$ and before demand. No consumption occurs between measurement and delivery. Customer deliveries, actual visits, next stock and lost demand satisfy

$$0\le d_n(a)\le\min\{C_V k_n(a_n),C_n-x_n\},\qquad y_n=(x_n+d_n(a)-U_n)^+,\quad S_n=(U_n-x_n-d_n(a))^+.$$

Immediate system reward sums delivery rewards across customers less the transport cost of each actual visit, holding cost on inventory after delivery and expected shortage penalties. Each expected penalty uses that customer’s marginal demand law and the corresponding unmet quantity. Individual customer reward uses inventory before delivery for the holding charge and the same remaining terms.

$$g(x,a)=\sum_n[r_n(d_n(a))-c_n k_n(a_n)-h_n(x_n+d_n(a))-\mathbb E_F p_n(S_n)],\quad g_n(x_n,a_n)=r_n(d_n(a))-c_n k_n(a_n)-h_n(x_n)-\mathbb E_F p_n(S_n).$$

Start from a given feasible stationary deterministic policy. Each round observes customer inventories and actual visit counts under that fixed policy. Initial conditional visit probabilities and weights are given for each customer and inventory level. At each observation, the updated probability for each count at the observed inventory is its old probability times the sum of the initial weight and prior observations of that inventory, plus the indicator that the count was observed, all divided by the initial weight plus the updated observation count. Probabilities at other inventory levels remain unchanged.

Local state $(x,k)$ consists of inventory and a nonnegative integer number of available trips. The customer action $a_n\in\mathcal A(x,k)$ uses at most $k$ visits, with quantity $d$ limited by actual trip capacity and remaining storage. For the latest conditional probabilities $\hat p_n(l\mid y)$, the joint transition to next inventory and trip count is

$$\hat q_n(y,l\mid x,d)=\hat p_n(l\mid y)\begin{cases} f_n(x+d-y),&y>0,\\\sum_{u\ge x+d} f_n(u),&y=0.\end{cases}$$

For $0\le\alpha<1$, customer value ranges over all feasible nonanticipating local policies. The system continuation value allocates integer trip counts under aggregate fleet workload. Let $Q(\cdot\mid x,a)$ be the system inventory transition law induced by joint demand. Starting at $\hat\pi_0$, update for a given number of rounds or until the convergence condition holds, subject to

$$\begin{aligned}V_n^*(x,k)&=\sup\mathbb E_{\hat q_n}\!\left[\sum_{t\ge0}\alpha^t g_n(X_{nt},A_{nt})\mid X_{n0}=x,K_{n0}=k\right],\\\hat V(x)&=\max_{k_n\in\mathbb Z_{\ge0},\ \sum_n t_n k_n\le MT}\sum_n V_n^*(x_n,k_n),\\\hat\pi_{i+1}(x)&\in\arg\max_{a\in\mathcal A(x)}\left[g(x,a)+\alpha\mathbb E_{Y\sim Q(\cdot\mid x,a)}\hat V(Y)\right].\end{aligned}$$
