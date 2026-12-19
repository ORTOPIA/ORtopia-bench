# Stationary demand control for a reflected workload

## The operating problem

Product $i=1,\ldots,I$ pairs a good with a predetermined lead $d_i\ge0$. Require $\Pr\{\text{time from order to completion for class }i>d_i\}\le\epsilon_i=0$. An arriving customer sees $(p(t),d)$ and buys one option or leaves. For variants of the same good, $d_i>d_j$ implies $p_i<p_j$. For every $d$, feasible prices $p\in\mathcal P\subseteq\mathbb R^I$ generate a convex image $\mathcal L(d)=\{\lambda(p;d):p\in\mathcal P\}\subseteq\mathbb R_+^I$. Demand is bounded and continuously differentiable in prices and leads, strictly decreasing in own price, and tends to zero at a finite own null price with the other prices and leads fixed. An inverse price map exists on the image. Revenue per unit time $r(\lambda;d)=\lambda^Tp(\lambda;d)$ is bounded, strictly concave and twice continuously differentiable in demand, with a finite maximizer. The paper also assumes differentiability along appropriate menu sequences with leads tending to zero.

Choose nonanticipating rates $\lambda(t)\in\mathcal L(d)$, cumulative processing times $T_i$ and cumulative expedited counts $B_i$. Class service times are iid with mean $m_i=1/\mu_i>0$ and finite squared coefficient of variation $\xi_i$. The unit Poisson arrival clocks $N_i$ and service-count primitives $S_i$ are mutually independent across products. Separate queues of unlimited waiting capacity share a single server, with FIFO service within class and preemptive resume. Each $T_i$ is continuous and nondecreasing from zero and increases only when its class has work. For every $0\le s\le t$, $\sum_i[T_i(t)-T_i(s)]\le t-s$. Cumulative idleness is $t-\sum_iT_i(t)$. Expediting completes and removes an outstanding order immediately at cost $c_i$. Label classes so $c_1\mu_1\ge\cdots\ge c_I\mu_I$. Starting with $Q(0)=B(0)=0$, impose

$$Q_i(t)=N_i\!\left(\int_0^t\lambda_i(s)ds\right)-S_i(T_i(t))-B_i(t)\ge0.$$

All decisions at $t$ use information available through $t$. The physical objective (3) maximizes the ordinary limit $\lim_{t\to\infty}t^{-1}\mathbb E[\int_0^t r(\lambda(s);d)ds-c^TB(t)]$.

## From revenue and service to the class diffusion

Let $\hat\lambda=\arg\max_{\mathcal L(d)}r$ and, by (4), $\bar\lambda=\arg\max\{r(\lambda;d):\lambda\in\mathcal L(d),\ m^T\lambda=1\}$. Full utilization must be attainable at nonnegative prices. Both optimizers have positive coordinates. Define

$$\Lambda=\sum_i\hat\lambda_i,\quad n=\sqrt\Lambda,\quad \bar\rho_i=m_i\bar\lambda_i,\quad \hat x=\hat\lambda/\Lambda,\quad \tilde\lambda=\bar\lambda/\Lambda,\quad \tilde\mu=\mu/\Lambda,\quad \tilde m_i=1/\tilde\mu_i,$$
$$\tilde d=nd,\quad \tilde c=nc,\quad b_i=\tilde\lambda_i\tilde d_i,\quad \kappa=(\hat\lambda-\bar\lambda)/n.\tag{11, offset}$$

Equation (5) truncates each demand coordinate separately. The adjacent unnumbered expression truncates the aggregate load once:

$$\lambda(t)=[\bar\lambda-n\theta(t)]^+=[\hat\lambda-n(\kappa+\theta(t))]^+,\qquad \rho(t)=\left[1-\sum_i\frac{n}{\mu_i}\theta_i(t)\right]^+\quad\text{(printed load)}.$$

The expansion assumes every adjusted demand is positive and $n\theta(t)\ll\bar\lambda$. In this regime aggregation gives the printed load. The approximation concerns proportionally large markets and processing rates, near-full utilization, and promises modest in absolute time but long relative to individual service. Both nominal rates are of order $\Lambda$ with their difference on the $n$ scale.

Define $\tilde r(x;\tilde d)=r(\Lambda x;\tilde d/n)/\Lambda$. At $\hat x$, $\nabla_x\tilde r(\hat x;\tilde d)=0$. The physical revenue expansion introducing (12) reads

$$\begin{aligned}r(\lambda(t);d)&=\Lambda\tilde r\bigl([\hat x-(\kappa+\theta(t))/n]^+;\tilde d\bigr)\\&=\Lambda\tilde r(\hat x;d)-(\kappa+\theta(t))^TA(\kappa+\theta(t))+o(1),\\ A&=-\tfrac12\nabla_x^2\tilde r(\hat x;\tilde d).\end{aligned}$$

The constant on the second line prints the physical lead $d$. The normalized definition and Hessian use $\tilde d$.

Put $Z=Q/n$, $Y_i=n(\bar\rho_it-T_i)$, $D=B/n$, $M=\operatorname{diag}(\tilde\mu_i)$ and $\Sigma=\operatorname{diag}(\sqrt{\tilde\lambda_i(1+\xi_i)})$. Arrival and service variance rates contribute $\tilde\lambda_i$ and $\tilde\lambda_i\xi_i$. Use a standard $I$-dimensional Brownian motion $X$ starting at zero almost surely, with its generated filtration. Equations (6)–(10) require

$$dZ=-\theta\,dt+\Sigma\,dX+M\,dY-dD,\qquad Z(0)=0,\qquad 0\le Z(t)\le b\quad(t\ge0).$$

Choose a nonanticipating, measurable stationary Markov class drift taking values in $[-K,K]^I$ and adapted càdlàg allocations and expediting processes $Y,D$. Each $D_i$ and the aggregate idleness $L=\sum_iY_i$ are continuous and nondecreasing from zero. Individual allocation deviations can decrease. The parent objective (13) minimizes

$$\limsup_{t\to\infty}t^{-1}\mathbb E\left[\int_0^t(2\kappa^TA\theta(s)+\theta(s)^TA\theta(s))ds+\tilde c^TD(t)\right].$$

For any fixed feasible drift, (17) chooses feasible $Y,D$ to minimize $\limsup_{t\to\infty}t^{-1}\mathbb E[\tilde c^TD(t)]$.

## The stationary workload decision

Define $W=\tilde m^TZ$, $U=\tilde m^TD$, $H=\tilde w=\tilde m^Tb$, $a=\alpha_w=(\tilde m^TA^{-1}\tilde m)^{-1}>0$, $k=\kappa_w=\tilde m^T\kappa$, $g=\tilde c_I\tilde\mu_I=c_I\mu_I/n$, and $q=\sigma_w^2=\sum_i\tilde m_i^2\tilde\lambda_i(1+\xi_i)$. Choose one nonanticipating measurable stationary Markov function $\psi:[0,H]\to[-K',K']$. Minimize

$$J(\psi)=\limsup_{t\to\infty}\frac1t\mathbb E\left[\int_0^t a\,[\psi(W(s))+k]^2ds+gU(t)\right].\tag{26}$$

From $W(0)=L(0)=U(0)=0$, impose for all $t\ge0$

$$0\le W(t)\le H,\tag{16}$$
$$dW(t)=-\psi(W(t))dt+\sqrt q\,dX_w(t)+dL(t)-dU(t),\tag{25}$$
$$\int_0^t\mathbf1_{\{W(s)>0\}}dL(s)=0,\qquad \int_0^t\mathbf1_{\{W(s)<H\}}dU(s)=0.\tag{18}$$

Section 3.3 evaluates the time-indexed action of (25) at current workload. The full action interval is legal at every state, including the endpoints. Reflection induces both continuous nondecreasing regulators. Lower reflection incurs zero direct charge. Projecting the parent gives $N_w=\tilde m^T\Sigma X$, $[N_w]_t=qt$ and $\tilde m^TM=\mathbf1^T$. Page 7 describes $X_w$ as standard and also assigns it infinitesimal variance $q$. For $q>0$, take $X_w=N_w/\sqrt q$ in the inherited filtration. Then $\sqrt q X_w=N_w$ on the same paths, $[X_w]_t=t$ and $[W]_t=qt$. Applying $q$ to the driver as well would give workload variance rate $q^2$.

Under the stated cost order, (19)–(20) give $D_i=0$ for $i\ne I$, $D_I=\tilde\mu_IU$ and $Z_i=b_iW/H$ for $H>0$. Least-slack allocation maintains $Z_i/b_i=W/H$ for $b_i>0$. For $u=\tilde m^T\theta$, equation (22) minimizes the parent running cost subject to this aggregate equality, giving $\theta(u)=aA^{-1}\tilde m(u+k)-\kappa$. Equation (30) uses $u=\psi^*(w)$. Equation (5) and inverse demand give the corresponding demand and prices. Integrated (6) yields $Y_i=\tilde m_i[Z_i-Z_i(0)+\int_0^t\theta_i(s)ds-(\Sigma X)_i+D_i]$. Summing gives $L$. This reconstruction can be obtained without interpreting the undefined $\Theta$ in the footnote quoting the unavailable companion.

The parent box is absent from the printed minimization in (22). The paper gives no general conversion between $K$ and $K'$. On the ten generated inputs the affine lift stays within the parent box and demand image throughout the scalar interval. Substitution gives the raw parent running cost $a(u+k)^2-\kappa^TA\kappa$. Equation (23) prints a plus before the constant. The paper discards a constant in (24). The selected objective (26) charges the displayed square and the upper push.

## Generated input family

The cases have distinct goods, price domain \([0,P]^I\) and class demand \(\lambda_i=T_i(\ell)(1-p_i/P)\), with \(T_i(\ell)=B_i/(1+\ell_i)\). At the specified lead times, \(T_i(d)=2Ns_i\), \(\sum_i s_i=1\), \(N=n^2\), and \(\mu_i=N\rho\). Use the data of each instance to obtain the nominal optimizations, scalar costs and legal action bounds. A reported policy must define a feasible action at every workload including both reflecting endpoints. Certify the minimum average diffusion cost by comparison with all admissible rules, and state any remaining numerical enclosure. Keep the expediting conversion in the units of the given class and service scale.

Source: Çelik and Maglaras (2008), physical PDF pages 3–9, including (16), (18), (25), (26) and (30).
