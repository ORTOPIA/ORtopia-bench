# Stationary Workload Control with Lead-Time Guarantees

A make-to-order firm offers $I$ product classes. Each class $i$ pairs a good with a promised lead time $d_i\ge0$. The probability that an order takes longer than its promised lead time to complete is zero. The firm adjusts demand to control the workload of unfinished orders. It seeks a stationary feedback rule based only on current workload that minimizes long-run average cost.

Orders of each class arrive according to a nonhomogeneous Poisson process. Processing times within a class are independent and identically distributed with mean $1/\mu_i>0$ and finite squared coefficient of variation $\xi_i$. The primitive arrival and service processes are independent of one another and across classes. Expediting a class-$i$ order costs $c_i$. Classes are indexed so that $c_1\mu_1\ge\cdots\ge c_I\mu_I$.

For a given lead-time vector $d$ and feasible price set $\mathcal P$, the attainable demand-rate set $\mathcal L(d)=\{\lambda(p;d):p\in\mathcal P\}\subseteq\mathbb R_+^I$ is convex. Demand is bounded and continuously differentiable in prices and lead times. Each class's demand is strictly decreasing in its own price and tends to zero as that price approaches a finite value with the other prices fixed. For the same good, a longer lead time carries a lower price. Inverse demand $p(\lambda;d)$ exists. The revenue rate $r(\lambda;d)=\lambda^\top p(\lambda;d)$ is bounded, strictly concave and twice continuously differentiable and has a finite maximizer.

Let $\hat\lambda$ and $\bar\lambda$ be the nominal revenue-maximizing demand rates without a capacity restriction and at full utilization, respectively. Some nonnegative price vector achieves full utilization. Both nominal demand vectors have strictly positive components. Define

$$\hat\lambda=\arg\max_{\lambda\in\mathcal L(d)}r(\lambda;d),\qquad \bar\lambda=\arg\max_{\lambda\in\mathcal L(d),\ \sum_i\lambda_i/\mu_i=1}r(\lambda;d),\qquad \Lambda=\sum_i\hat\lambda_i.$$

Market size $\Lambda$ determines the scaled quantities and workload weights $\tilde m_i$ as follows.

$$\tilde\lambda=\bar\lambda/\Lambda,\qquad \tilde\mu_i=\mu_i/\Lambda,\qquad \tilde m_i=1/\tilde\mu_i,\qquad \tilde d=\sqrt\Lambda\,d,\qquad \tilde c=\sqrt\Lambda\,c.$$

Let $\tilde r(x;\tilde d)=r(\Lambda x;\tilde d/\sqrt\Lambda)/\Lambda$ and $\hat x=\hat\lambda/\Lambda$, with $\nabla_x\tilde r(\hat x;\tilde d)=0$. The revenue curvature matrix $A$, demand offset vector $\kappa$ and class backlog allowances $b_i$ are

$$A=-\tfrac12\nabla_x^2\tilde r(\hat x;\tilde d),\qquad \kappa=(\hat\lambda-\bar\lambda)/\sqrt\Lambda,\qquad b_i=\tilde\lambda_i\tilde d_i.$$

The workload ceiling, variance rate, loss coefficient and offset are respectively

$$\tilde w=\tilde m^\top b,\quad \sigma_w^2=\sum_i(1+\xi_i)\tilde m_i^2\tilde\lambda_i,\quad \alpha_w=(\tilde m^\top A^{-1}\tilde m)^{-1}>0,\quad \kappa_w=\tilde m^\top\kappa.$$

Workload $W(t)$ is the sum of scaled class backlogs weighted by $\tilde m_i$. Given the action bound $K'$, choose a nonanticipating measurable stationary Markov rule $\psi:[0,\tilde w]\to[-K',K']$. Let $X_w$ be standard Brownian motion, $L(t)$ cumulative idleness and $U(t)$ cumulative expedited workload. For all $t\ge0$, require

$$W(0)=L(0)=U(0)=0,\qquad 0\le W(t)\le\tilde w,$$

$$dW(t)=-\psi(W(t))\,dt+\sigma_w\,dX_w(t)+dL(t)-dU(t).$$

The processes $L,U$ are continuous and nondecreasing. They may increase only at the lower and upper workload boundaries, respectively, and satisfy

$$\int_0^t\mathbf1_{\{W(s)>0\}}\,dL(s)=0,\qquad \int_0^t\mathbf1_{\{W(s)<\tilde w\}}\,dU(s)=0.$$

Expediting costs $\tilde c_I\tilde\mu_I$ per unit of workload. Idleness carries no direct charge. The firm's objective is

$$\min_{\psi}\ \limsup_{t\to\infty}\frac1t\,\mathbb E\!\left[\int_0^t\alpha_w\bigl(\psi(W(s))+\kappa_w\bigr)^2\,ds+\tilde c_I\tilde\mu_I\,U(t)\right].$$
