# Discounted feed-forward reflected Brownian motion input control with linear costs

## Network and decision

A network manager regulates admission from a thin stream of external arrivals at each buffer of a feed-forward queueing network. Regular jobs enter only buffer zero and must be admitted. Routing and service capacity are fixed. There are $K$ downstream buffers, where $K$ is a nonnegative integer, and $d=K+1$ buffers in total. Buffer indices $k,\ell$ run from $0$ through $K$. If $K\ge 1$, a job completing service at buffer zero goes to buffer $k$ with probability $p_k>0$ for $k=1,\ldots,K$. The routing vector is $p=(p_1,\ldots,p_K)^\top$, with $\sum_{k=1}^K p_k=1$. Jobs leave after downstream service. If $K=0$, there is no downstream routing and jobs leave after service at buffer zero.

The model is the continuous-time discounted drift-control problem of Section 3.1 with the linear-cost feed-forward data of Sections 6.1–6.2. For a prescribed initial buffer state $z\in\mathbb R_+^d$, the manager chooses one measurable stationary Markov policy $u$. At every time $t\ge 0$, the policy observes the full current state $Z^u(t)$ and applies $\theta(t)=u(Z^u(t))$. The same map is used throughout the infinite horizon, and decisions do not anticipate future Brownian increments.

## Admission actions and network data

At each buffer $k$, let $\eta_k\ge 0$ be the thin-stream rate parameter and $\beta_k\ge 0$ the heavy-traffic service-rate correction. At buffer zero, the action endpoints are $\underline\theta_0=\beta_0-\eta_0$ and $\overline\theta_0=\beta_0$. For each downstream buffer $k=1,\ldots,K$, they are $\underline\theta_k=\beta_k-\eta_k-p_k\beta_0$ and $\overline\theta_k=\beta_k-p_k\beta_0$.

For each buffer and time, the shutoff fraction $\delta_k(t)\in[0,1]$ gives the action $\theta_k(t)=\underline\theta_k+\eta_k\delta_k(t)$. Fractions zero and one represent full admission and full shutoff, respectively. The nonnegative slope of the conversion on page 26 yields the ordered endpoints above and resolves the reversal of the endpoint labels on page 27. If $\eta_k>0$, the action determines the fraction as $(\theta_k(t)-\underline\theta_k)/\eta_k$. If $\eta_k=0$, every fraction gives the same action and the interval is a singleton.

The admissible action set is the full box $\Theta=\prod_{k=0}^K[\underline\theta_k,\overline\theta_k]$. The policy class $\mathcal U$ consists of all measurable maps from the closed nonnegative orthant $\mathbb R_+^d$ into $\Theta$. At every state, including boundary states, any combination of coordinate values within their respective closed intervals is admissible. If all intervals are singletons, the action is fixed at every state.

Let $\mu_0>0$ be the baseline service rate at buffer zero. In the underlying queue, the regular arrival rate parameter is $\lambda=\mu_0$ and the downstream baseline service rates are $\mu_k=p_k\mu_0$. Let $a^2\ge 0$ be the squared coefficient of variation of regular interarrival times and $s_k^2\ge 0$ the squared coefficient of variation of service times at buffer $k$. These data determine the per-unit-time covariance matrix $A$.

- At buffer zero, $A_{00}=\mu_0(s_0^2+a^2)$.
- For each downstream buffer $k=1,\ldots,K$, $A_{0k}=A_{k0}=-\mu_0p_ks_0^2$ and $A_{kk}=\mu_0[p_k(1-p_k)+p_k^2s_0^2+p_ks_k^2]$.
- For each pair of distinct downstream indices $k,\ell$, $A_{k\ell}=\mu_0p_kp_\ell(s_0^2-1)$.

The constructed $A$ must be symmetric positive definite. When $K=0$, only $A_{00}$ is present and it must be strictly positive. The exogenous driver $W$ is a $d$-dimensional zero-drift Brownian motion with $W(0)=0$. Its paths are continuous and its increments on disjoint time intervals are independent. For $0\le s<t$, the increment $W(t)-W(s)$ is centered Gaussian with covariance $(t-s)A$.

## Reflected state dynamics

The reflection matrix $R$ has ones on the diagonal, entry $-p_k$ in row $k$ and column zero for each downstream buffer, and zeros in every other off-diagonal entry. When $K=0$, $R=[1]$. With $I$ the $d$-dimensional identity, $Q=I-R$ is entrywise nonnegative and satisfies $Q^2=0$, so its spectral radius is $\rho(Q)=0<1$. For every buffer $k$, column $k$ of $R$ gives the reflection direction on the face $S_k=\{z\in\mathbb R_+^d:z_k=0\}$.

At every $t\ge 0$, the state satisfies $Z^u(t)=z+W(t)-\int_0^t\theta(s)\,\mathrm ds+RY^u(t)$, with $Z^u(0)=z$ and $Z^u(t)\in\mathbb R_+^d$. The controlled drift is $-\theta(t)$. The reflection adjustment in coordinate zero is $Y_0^u(t)$. In each downstream coordinate $k$, it is $Y_k^u(t)-p_kY_0^u(t)$.

For each $k=0,\ldots,K$, the regulator $Y_k^u$ is continuous and nondecreasing over the entire horizon, starts at $Y_k^u(0)=0$, and can increase only when $Z_k^u(t)=0$. Each regulator obeys this support condition even when several coordinates are zero at once. For a given trajectory, let $X_k(t)=z_k+W_k(t)-\int_0^t\theta_k(s)\,\mathrm ds$ be the input before reflection. The buffer-zero regulator $Y_0^u(t)$ is the supremum over $0\le s\le t$ of the shortfall of $X_0(s)$ below zero, with the shortfall set to zero for nonnegative input. Each downstream regulator $Y_k^u(t)$ applies the same rule to $X_k(s)-p_kY_0^u(s)$.

In the queueing interpretation, the cumulative shutoff time is $\Delta_k(t)=\int_0^t\delta_k(s)\,\mathrm ds$, and the diffusion-limit regulator is cumulative idleness $I_k(t)$ scaled as $Y_k(t)=\mu_k I_k(t)$. At positive integer scale $n$, the underlying queueing rates are $\lambda^n=n\lambda$, $\eta_k^n=\sqrt n\,\eta_k$, and $\mu_k^n=n\mu_k+\sqrt n\,\beta_k$.

## Discounted objective

The nonnegative vectors $h,c\in\mathbb R_+^d$ give the holding and linear action cost coefficients, respectively. For every admissible state and action, the running rate is $c(z,\theta)=h^\top z+c^\top\theta$. It is continuous and may be signed. Boundedness of $\Theta$ gives the uniform growth bound $|c(z,\theta)|\le\alpha_2(1+\|z\|_2^{\beta_2})$ for some $\alpha_2>0$ with $\beta_2=1$.

For every $t\ge 0$, cumulative cost is $C^u(t)=\int_0^t c(Z^u(s),u(Z^u(s)))\,\mathrm ds+\kappa\cdot Y^u(t)$, with boundary penalty vector fixed at $\kappa=0$. On the same trajectory, the queueing cost proxy minus cumulative cost equals $\xi(t)-C^u(t)=t\sum_{k=0}^K c_k(\eta_k-\overline\theta_k)$. This policy-independent difference may be negative, zero, or positive.

For a fixed discount rate $r>0$, the policy value is $V^u(z)=\mathbb E_z[\int_0^\infty e^{-rt}\,\mathrm dC^u(t)]$, where $\mathbb E_z$ is expectation under the controlled process initialized at $z$. Equivalently, discount the rate $h^\top Z^u(t)+c^\top u(Z^u(t))$ by $e^{-rt}$, integrate it in continuous time from zero to infinity, and average over trajectories. The objective consists entirely of this running accumulation. For each prescribed initial state, the manager minimizes $V^u(z)$ over $u\in\mathcal U$, with value written as $V(z)=\min_{u\in\mathcal U}V^u(z)$.

## Conditional Hamilton–Jacobi–Bellman characterization

For a smooth function $f$, the operator $\mathcal L f(z)$ takes the second partial derivative with respect to coordinates $k$ and $\ell$ for each ordered pair $k,\ell=0,\ldots,K$, sums those derivatives weighted by $A_{k\ell}$, and divides by two. The vector $\mathcal D f(z)=R^\top\nabla f(z)$ collects the derivatives along the columns of $R$.

At every $z\in\mathbb R_+^d$, the Hamilton–Jacobi–Bellman equation subtracts the maximum of $\theta\cdot\nabla V(z)-c(z,\theta)$ over $\theta\in\Theta$ from $\mathcal L V(z)$ and sets the result equal to $rV(z)$. On every face $S_k$, the boundary condition is $\mathcal D_k V(z)=-\kappa_k=0$. At a face intersection, the condition for each incident face applies.

Verification is conditional on the existence of a $C^2$ solution on an open neighborhood of the closed orthant, with polynomial growth of both the solution and its gradient. Under these hypotheses, an optimal policy $u^*$ can select a maximizing action at each state. The stated selector takes $\overline\theta_k$ if $(\nabla V(z))_k\ge c_k$ and $\underline\theta_k$ if $(\nabla V(z))_k<c_k$. At equality, every value in the coordinate interval maximizes the score, and the stated selector takes its upper endpoint. The admissible policy class $\mathcal U$ permits the full interval at every state.
