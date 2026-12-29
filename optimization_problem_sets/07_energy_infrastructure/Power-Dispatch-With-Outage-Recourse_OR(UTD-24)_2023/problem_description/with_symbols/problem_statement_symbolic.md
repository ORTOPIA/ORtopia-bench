# Single-Bus Generation Dispatch with Individual Generator Outages

Schedule the generators $G$ on one bus for one period. Demand is $D\ge0$ and capacities are $U_i\ge0$. Each case $k$ in the nonempty finite outage set $K$ takes one generator $f_k$ offline. These generators are distinct and exclude the designated responder $r$.

Choose continuous normal outputs $p_i$, signed continuous adjustments $\delta_k$ and nonnegative continuous shortages $\sigma_k$. Normal generation must meet demand. In case $k$, generator $f_k$ produces zero, the responder produces $p_r+\delta_k$ and all other outputs are unchanged. All outputs respect capacity in every case. Outage generation plus shortage meets the same demand.

Normal cost coefficients are $q_i>0,c_i\ge0$. Common shortage coefficients are $Q>0,B\ge0$. Minimize the normal cost plus the arithmetic mean of outage penalties. Outage outputs and adjustments carry no separate cost.

$$
\begin{aligned}
0\le p_i&\le U_i &&(i\in G),&
\sum_{i\in G}p_i&=D,\\
0\le p_r+\delta_k&\le U_r &&(k\in K),&
\sigma_k&\ge0 \quad(k\in K),\\
\delta_k+\sigma_k&=p_{f_k} &&(k\in K).
\end{aligned}
$$

The final equality follows by subtracting the normal balance from each outage balance.
$$
\min_{p,\delta,\sigma}
\sum_{i\in G}(q_i p_i^2+c_i p_i)
+\frac{1}{|K|}\sum_{k\in K}(Q\sigma_k^2+B\sigma_k).
$$
