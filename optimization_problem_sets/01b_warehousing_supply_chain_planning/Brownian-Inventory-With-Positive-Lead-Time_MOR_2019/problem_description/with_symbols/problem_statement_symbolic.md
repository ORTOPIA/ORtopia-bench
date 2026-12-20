# Continuous-review Brownian inventory control with a positive replenishment lead time

An inventory manager controls a storage system whose content fluctuates continuously. The manager can initiate replenishment or remove inventory at any time $t\ge0$. Every replenishment arrives after the same fixed, finite lead time $\ell>0$ and is charged when initiated. A removal takes effect and is charged immediately. Holding costs accrue on actual on-hand content, which may be negative. The planning horizon is continuous and infinite.

## Data and information

The manager knows the fixed inputs before control begins. The canonical sample space is $\Omega=C([0,\infty),\mathbb R)$. For every $\omega\in\Omega$ and $t\ge0$, the coordinate process reads $W_t(\omega)=\omega(t)$. All coordinate evaluations generate $\mathcal F=\sigma(W_t:t\ge0)$. At time $t$, the manager has the history through the current observation, represented by $\mathcal F_t=\sigma(W_s:0\le s\le t)$.

The Brownian law $\mathbb P$ on $(\Omega,\mathcal F)$ is determined by the drift $\mu$ and variance rate $\sigma^2$. Under this law, $W_0=0$ almost surely. For every $0\le s<t$, the increment $W_t-W_s$ is independent of $\mathcal F_s$ and has a normal law with mean $(t-s)\mu$ and variance $(t-s)\sigma^2$. The drift is a finite real number and the variance rate is finite and nonnegative. The operator $\mathbb E$ takes expectation under $\mathbb P$.

The finite discount rate $\gamma>0$ gives the factor $e^{-\gamma t}$ at time $t$. The unit adjustment cost coefficients $k^\uparrow$ and $k^\downarrow$ are fixed finite real numbers. For nonnegative action amounts $\xi^\uparrow$ and $\xi^\downarrow$, the proportional charge is $\phi(\xi^\uparrow,\xi^\downarrow)=k^\uparrow\xi^\uparrow+k^\downarrow\xi^\downarrow$. The holding cost rate $h:\mathbb R\to[0,\infty)$ is convex and piecewise twice continuously differentiable, with $h(0)=0$. There must exist a finite $M>0$ such that $|h'(x)|\le M$ wherever $h'$ is defined.

The initial profile $\mathscr X=\mathscr X_0$ is fixed before any time-zero action and may be any element of $\mathbb D$. The state space $\mathbb D$ consists of nondecreasing real-valued functions $f$ on $[0,\infty)$ that are right-continuous, have finite left limits at every $u>0$, and satisfy $f(u)=f(\ell)$ for every $u\ge\ell$. A jump at $\ell$ is allowed. The coordinate $\mathscr X_0(0)$ gives initial on-hand content. When a profile is specified by a history of pre-horizon replenishment orders, $\mathscr X_0(u)$ adds to that content the outstanding quantities due by $u$, including receipts due exactly at $u$. The domain $\mathbb D$ also admits profiles specified directly as functions. Any order initiated at time zero is recorded in the policy.

## Decisions and admissibility

The manager chooses a policy $\pi=(Y^\uparrow,Y^\downarrow)$ consisting of two real-valued cumulative processes on the canonical paths. The value $Y^\uparrow(t)$ counts replenishment quantities initiated through $t$, and $Y^\downarrow(t)$ counts quantities removed through $t$. Both include any initial action. For every $t\ge0$ and each direction $i\in\{\uparrow,\downarrow\}$, $Y^i(t)$ must be $\mathcal F_t$-measurable. Along each control path, $0\le Y^i(r)\le Y^i(t)$ for every $0\le r\le t$ and each direction $i$. The same admissibility conditions apply to removals at every inventory level, including negative content. Neither cumulative process has a finite pointwise upper bound, and on-hand content has no hard inventory bound.

The admissible set $\Pi$ consists of policies satisfying these conditions and $\mathbb E[\int_0^\infty e^{-\gamma t}(dY^\uparrow(t)+dY^\downarrow(t))]<\infty$. This condition takes a single expectation of the sum of the two discounted physical adjustment quantities, including any initial increments. It applies even when all costs vanish.

## Inventory evolution

At time $t$, the profile $\mathscr X_t$ tracks on-hand content and the cumulative replenishment quantities due within each look-ahead $u$. On each path, for every $t>0$ and $0\le u\le\ell$, the state is $\mathscr X_t(u)=\mathscr X_0(t+u)+Y^\uparrow(t+u-\ell)-Y^\downarrow(t)+W_t$. For every $u>\ell$, set $\mathscr X_t(u)=\mathscr X_t(\ell)$. The term $Y^\uparrow(r)$ at the cutoff $r=t+u-\ell$ counts control-horizon initiations through $r$, including any initiation exactly at the cutoff. For $r<0$, this count is empty, so $Y^\uparrow(r)=0$. Any pre-horizon receipts represented in the input enter through $\mathscr X_0(t+u)$. At $r=0$, use the actual time-zero initiation $Y^\uparrow(0)$. Consequently, on-hand content for $t>0$ is $H_t=\mathscr X_t(0)=\mathscr X_0(t)+Y^\uparrow(t-\ell)-Y^\downarrow(t)+W_t$.

Immediately after the time-zero action, the profile is $\Phi_{Y^\uparrow(0),Y^\downarrow(0)}(\mathscr X)$. For every $u\ge0$, its value is $\mathscr X(u)-Y^\downarrow(0)+Y^\uparrow(0)\mathbf 1_{\{u\ge\ell\}}$. Thus $H_0=\mathscr X(0)-Y^\downarrow(0)$, and the time-zero replenishment first enters the profile at $u=\ell$.

## Objective

For the fixed initial profile, the manager seeks the infimum $C^*(\mathscr X)=\inf_{\pi\in\Pi}C(\mathscr X,\pi)$, where $C(\mathscr X,\pi)=\mathbb E[\int_0^\infty e^{-\gamma t}h(H_t)\,dt+\int_0^\infty e^{-\gamma t}(k^\uparrow\,dY^\uparrow(t)+k^\downarrow\,dY^\downarrow(t))]$. The first integral accumulates holding costs continuously along each path. The second charges each adjustment increment at its own time. Replenishments are discounted at initiation, and time-zero increments enter at unit discount. The expectation is taken over the sum of the two pathwise costs.
