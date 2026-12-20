# Charging station locations and capacities under uncertain range and traffic equilibrium

**Network and decisions.** Let \(K,A,W,N,P^w\) denote nodes, links, origin–destination pairs, vehicle classes and the paths for pair \(w\). Propulsion identifies EV and gasoline classes. A path retains its ordered occurrences for measuring distance. \(\delta_{a,p}^w\) records binary link membership for flow and time accounting. The planning vector is \(X=(x,u,y)\), where \(x_k\) opens a station, \(u_k\) counts its chargers and \(y_p^{w,n}\) enables a path for a class. The feasible set $\Omega$ requires $x_k,y_p^{w,n}\in\{0,1\}$, $u_k\in\{0,\ldots,m\}$ and $u_k\le mx_k$.

Vehicles start fully charged. Installed stations divide each path into segments of lengths $l_{s,p}^w$. All segments on one journey share a realization of range $D^n$ with CDF $G^n$. Require $G^n(\max_s l_{s,p}^w)\le\alpha+1-y_p^{w,n}$.

**Equilibrium.** Independent demands satisfy \(Q^{w,n}\sim\mathrm{Pois}(q^{w,n})\), \(q^{w,n}>0\). For given \(X\), \(\Theta(X)\) requires flow conservation and \(0\le f_p^{w,n}\le M y_p^{w,n}\). Independent path counts satisfy \(F_p^{w,n}\sim\mathrm{Pois}(f_p^{w,n})\). Then \(Q_a=\sum_{w,p,n}\delta_{a,p}^w F_p^{w,n}\) is marginally Poisson with mean \(q_a=\sum_{w,p,n}\delta_{a,p}^w f_p^{w,n}\). Restricting the sum to a class gives its link mean, and restricting it to gasoline classes gives \(q_a^g\). Shared path counts can couple different links.

For a given plan \(X\), the set of equilibrium flows is \(\arg\min_{g\in\Theta(X)}Z(g)\). With flows and times evaluated at \(g\), the objective is

\[Z(g)=-\sum_{w,n}q^{w,n}\,\mathbb E[\min_{p\in P^w}t_p^w\mid\mathbf t^w(g)]+\sum_a q_a t_a(q_a)-\sum_a\int_0^{q_a}t_a(q_a)\,dq.\]

Travellers choose paths independently. For origin–destination pair \(w\) and class \(n\), the probability of choosing path \(p\) is \(\mathbb P_p^{w,n}=\Pr(t_p^w\le t_l^w\ \forall l\in P^w,\ l\ne p\mid y_p^{w,n}=1)\). Assume independent link perception errors \(\varepsilon_a\sim\mathcal N(0,(\phi t_a^0)^2)\), with the same law across classes. Overlapping paths share link errors.

**Time, arrivals and emissions.** Write \(\kappa_a=0.15t_a^0/C_a^4\). Then \(t_a(q_a)=t_a^0+\kappa_a q_a^4\), \(\hat t_a=t_a(q_a)+b_{2a}q_a\), and \(t_p^w=\sum_a\delta_{a,p}^w\hat t_a\). The coefficient \(b_{2a}\) accounts for the Poisson correction. When a Taylor expansion point \(s_a\) is specified, \(b_{2a}=t_a''(s_a)/2=6\kappa_a s_a^2\). Road time drives route choice. Gasoline CO per vehicle on a link is \(e_a^g=11.063927\,\hat t_a\exp(0.008493\,l_a/\hat t_a)\).

For each EV path, start with its mean flow at the destination and distribute accumulated mass backwards in equal shares to reachable preceding charging occurrences or the full-battery origin. Sum the mass at charging occurrences of site \(k\) across EV paths to obtain \(\lambda_k\). The origin terminates the allocation. Reachability requires $G^n(l)<\alpha$ for travel distance $l$. For positive arrivals and an admissible integer count, let \(a_1=1\), \(a_j=1+(\mu/\lambda)(j-1)a_{j-1}\) and

\[W(u,\lambda,\mu)=\frac{1}{\mu}+\frac{\lambda}{(u\mu-\lambda)^2[a_u+\lambda/(u\mu-\lambda)]}.\]

At station \(k\), charging times are independent and identically distributed exponential variables with per-charger service rate \(\mu_k\). A stationary queue requires the arrival rate to be strictly below the service rate. Mean station time \(W_k=W(u_k,\lambda_k,\mu_k)\) includes service time.

**Planning objective.** With \(c_k,h_k\) the opening and per-charger costs, \(v_1\) the value of time and \(v_2\) the CO price, minimize over \(X\in\Omega\) and qualifying \(f\)

\[\mathrm{PI}=\sum_k(c_k x_k+h_k u_k)+v_1\left(\sum_{w,p,n}t_p^w f_p^{w,n}+\sum_k\lambda_k W_k\right)+v_2\sum_a q_a^g e_a^g.\]

This permits a choice among lower-level minimizers when several exist.
