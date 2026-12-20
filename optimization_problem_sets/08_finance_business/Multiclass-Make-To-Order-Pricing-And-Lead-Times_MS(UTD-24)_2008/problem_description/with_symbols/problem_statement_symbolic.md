# Stationary demand control for a reflected workload

Product $i=1,\ldots,I$ pairs a good with a predetermined lead $d_i\ge0$. Require $\Pr\{\text{time from order to completion for class }i>d_i\}\le\epsilon_i=0$. An arriving customer sees $(p(t),d)$ and buys one option or leaves. For variants of the same good, $d_i>d_j$ implies $p_i<p_j$. For every $d$, feasible prices $p\in\mathcal P\subseteq\mathbb R^I$ generate a convex image $\mathcal L(d)=\{\lambda(p;d):p\in\mathcal P\}\subseteq\mathbb R_+^I$. Demand is bounded and continuously differentiable in prices and leads, strictly decreasing in own price, and tends to zero at a finite own null price with the other prices and leads fixed. An inverse price map exists on the image. Revenue per unit time $r(\lambda;d)=\lambda^Tp(\lambda;d)$ is bounded, strictly concave and twice continuously differentiable in demand, with a finite maximizer. Assume differentiability along appropriate menu sequences with leads tending to zero.

Choose nonanticipating rates $\lambda(t)\in\mathcal L(d)$, cumulative processing times $T_i$ and cumulative expedited counts $B_i$. Class service times are iid with mean $m_i=1/\mu_i>0$ and finite squared coefficient of variation $\xi_i$. The unit Poisson arrival clocks $N_i$ and service-count primitives $S_i$ are mutually independent across products. Separate queues of unlimited waiting capacity share a single server, with FIFO service within class and preemptive resume. Each $T_i$ is continuous and nondecreasing from zero and increases only when its class has work. For every $0\le s\le t$, $\sum_i[T_i(t)-T_i(s)]\le t-s$. Cumulative idleness is $t-\sum_iT_i(t)$. Expediting completes and removes an outstanding order immediately at cost $c_i$. Label classes so $c_1\mu_1\ge\cdots\ge c_I\mu_I$. Starting with $Q(0)=B(0)=0$, impose

$$Q_i(t)=N_i\!\left(\int_0^t\lambda_i(s)ds\right)-S_i(T_i(t))-B_i(t)\ge0.$$

All decisions at $t$ use information available through $t$. The physical objective maximizes the ordinary limit $\lim_{t\to\infty}t^{-1}\mathbb E[\int_0^t r(\lambda(s);d)ds-c^TB(t)]$.

Let $\hat\lambda=\arg\max_{\mathcal L(d)}r$ and $\bar\lambda=\arg\max\{r(\lambda;d):\lambda\in\mathcal L(d),\ m^T\lambda=1\}$. Full utilization must be attainable at nonnegative prices. Both optimizers have positive coordinates. Define

$$\Lambda=\sum_i\hat\lambda_i,\quad n=\sqrt\Lambda,\quad \bar\rho_i=m_i\bar\lambda_i,\quad \hat x=\hat\lambda/\Lambda,\quad \tilde\lambda=\bar\lambda/\Lambda,\quad \tilde\mu=\mu/\Lambda,\quad \tilde m_i=1/\tilde\mu_i,$$

$$\tilde d=nd,\quad \tilde c=nc,\quad b_i=\tilde\lambda_i\tilde d_i,\quad \kappa=(\hat\lambda-\bar\lambda)/n.$$

Define $\tilde r(x;\tilde d)=r(\Lambda x;\tilde d/n)/\Lambda$. At $\hat x$, $\nabla_x\tilde r(\hat x;\tilde d)=0$. The curvature matrix is $A=-\tfrac12\nabla_x^2\tilde r(\hat x;\tilde d)$.

Class adjustments $\theta$ give physical demand rates $\lambda(t)=[\bar\lambda-n\theta(t)]^+$, with componentwise positive part. Put $Z=Q/n$, $Y_i=n(\bar\rho_it-T_i)$, $D=B/n$, $M=\operatorname{diag}(\tilde\mu_i)$ and $\Sigma=\operatorname{diag}(\sqrt{\tilde\lambda_i(1+\xi_i)})$. Arrival and service variance rates contribute $\tilde\lambda_i$ and $\tilde\lambda_i\xi_i$. Use a standard $I$-dimensional Brownian motion $X$ starting at zero almost surely, with its generated filtration.

$$dZ=-\theta\,dt+\Sigma\,dX+M\,dY-dD,\qquad Z(0)=0,\qquad 0\le Z(t)\le b\quad(t\ge0).$$

Choose a nonanticipating, measurable stationary Markov class drift taking values in $[-K,K]^I$ and adapted càdlàg allocations and expediting processes $Y,D$. Each $D_i$ and the aggregate idleness $L=\sum_iY_i$ are continuous and nondecreasing from zero. Individual allocation deviations can decrease. The parent objective minimizes

$$\limsup_{t\to\infty}t^{-1}\mathbb E\left[\int_0^t(2\kappa^TA\theta(s)+\theta(s)^TA\theta(s))ds+\tilde c^TD(t)\right].$$

Define $W=\tilde m^TZ$, $U=\tilde m^TD$, $H=\tilde w=\tilde m^Tb$, $a=\alpha_w=(\tilde m^TA^{-1}\tilde m)^{-1}>0$, $k=\kappa_w=\tilde m^T\kappa$, $g=\tilde c_I\tilde\mu_I=c_I\mu_I/n$, and $q=\sigma_w^2=\sum_i\tilde m_i^2\tilde\lambda_i(1+\xi_i)$. Choose one nonanticipating measurable stationary Markov function $\psi:[0,H]\to[-K',K']$. Minimize

$$J(\psi)=\limsup_{t\to\infty}\frac1t\mathbb E\left[\int_0^t a\,[\psi(W(s))+k]^2ds+gU(t)\right].$$

From $W(0)=L(0)=U(0)=0$, impose for all $t\ge0$

$$0\le W(t)\le H,$$

$$dW(t)=-\psi(W(t))dt+\sqrt q\,dX_w(t)+dL(t)-dU(t),$$

$$\int_0^t\mathbf1_{\{W(s)>0\}}dL(s)=0,\qquad \int_0^t\mathbf1_{\{W(s)<H\}}dU(s)=0.$$

$X_w$ is standard Brownian motion. All actions in the interval are allowed at every state. The continuous nondecreasing processes $L,U$ represent cumulative idleness and expedited workload. Lower reflection has zero direct cost.
