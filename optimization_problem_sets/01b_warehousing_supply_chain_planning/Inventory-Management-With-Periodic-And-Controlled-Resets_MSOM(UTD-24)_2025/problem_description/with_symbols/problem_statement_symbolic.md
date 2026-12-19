# Discounted water inventory control with a flushing deadline

## State, information and decisions

In Section 2.1 of Lee et al., *Optimal Policy for Inventory Management with Periodic and Controlled Resets*, decision epochs are days \(n=0,1,\ldots\). Before acting, the manager observes stored water \(x_n\in\mathbb R_+\) and elapsed days \(t_n\in\mathbb Z_+=\{0,1,\ldots\}\). First choose \(r_n\in\{0,1\}\), where one flushes the entire tank and zero keeps it. Then choose a continuous purchase \(u_n\in\mathbb R_+\). Both decisions may use the initial state and past observations. The same decisions apply to every possible realization of today's as-yet unobserved demand \(w_n\). The disturbances \(w_n\in\mathbb R_+\) are exogenous and i.i.d. Physical PDF pages 8–9 give the timing, disturbance structure and state domains.

## Objective and feasibility

Given \((x_0,t_0)=(x,t)\), minimize over admissible policies the expected discounted cost \(J(x,t)\). The printed objective on physical page 10 is

\[
\min\;\mathbb E\!\left[\sum_{n=0}^{\infty}\gamma^n\left(c_u u_n-p(\xi_n+u_n-w_n)^-+q(\tau_n)\big[\xi_n+u_n-(\xi_n+u_n-w_n)^+\big]+c_r x_n r_n\right)\right].\tag{5}
\]

For every \(n\ge0\) impose

\[
\begin{aligned}
x_{n+1}&=(\xi_n+u_n-w_n)^+ &&\text{(6)}\\
t_{n+1}&=\tau_n+1 &&\text{(7)}\\
\xi_n&=x_n(1-r_n) &&\text{(8)}\\
\tau_n&=t_n(1-r_n) &&\text{(9)}\\
t_n&\le k &&\text{(10)}\\
r_n&\in\{0,1\} &&\text{(11)}\\
u_n&\in[0,c_{\max}-\xi_n] &&\text{(12).}
\end{aligned}
\]

Here \(a^+=\max(a,0)\) and **\(a^-=\min(a,0)\)**. The prose following (12) drops the leading minus from the shortage term. Equation (5) charges \(-p(z-w)^-=p\max(w-z,0)\) when \(z=\xi_n+u_n\) is available. Unused water is \(y=(z-w)^+\), consumption is \(z-y=\min(z,w)\), and unmet demand is lost. Daily cost is equivalently \(c_u u_n+p\max(w-z,0)+q(\tau_n)\min(z,w)+c_r x_n r_n\). The rates \(c_u,c_r,p\ge0\) apply per unit purchased, flushed and short, respectively. The nonnegative, nondecreasing function \(q:\mathbb R_+\to\mathbb R_+\) prices consumption at the post-decision age. The discount satisfies \(0\le\gamma<1\), with unit weight on day zero. Physical pages 10–11 define these charges and the capacity and age limits.

Write \(C=c_{\max}\ge0\). The elapsed-time limit \(k\) is a whole-day deadline, with \(k\ge1\) necessary for infinite operation. A flush sets the intermediate quantities \((\xi_n,\tau_n)=(0,0)\) and permits buying up to \(C\) immediately. Tomorrow's state is then \(((u_n-w_n)^+,1)\). Retaining the water at \(t_n=k\) would give \(t_{n+1}=k+1\), so a flush is compulsory. In general \(x_0\ge0\) and \(0\le t_0\le k\) is integral. Equation (12) allows \(x_0>C\) by requiring a flush before buying. All next-day inventories are at most \(C\).

## Source data and computed instances

Section 2.1 specifies neither a numerical starting state nor a common demand marginal, numerical rates, capacity, deadline or particular form of \(q\). The general value definition on physical pages 13–14 distinguishes \(J(x_0,t_0)\) from the fresh value \(v=J(0,0)\). The paper's truncated-normal example on physical page 25 is a separate choice of inputs.

The supplied computation covers ten synthetic finite rational i.i.d. laws. In each case the initial state is fixed, and the health table supplies \(q(0),\ldots,q(k-1)\). For a fresh cycle ending at its first subsequent flush \(1\le T\le k\), the cost at trial continuation \(s\) is \(A+Bs\), including the discounted purge charge in \(A\), with \(B=\mathbb E[\gamma^T]\le\gamma\). Its minimum over plans gives \(F(s)\), and \(F(v)=v\). At that value, each eligible initial state compares the best keep-and-purchase cost with \(c_rx_0+v\). A rational mesh aligned with capacity and interior demand atoms makes the operating objective concave on each mesh cell by backward induction. Its minimum over a continuous purchase interval occurs at the current stock or an eligible mesh endpoint. The recorded calculation uses these comparisons and exact rational arithmetic over the full horizon.

The analytic test input has \(C=1,\ k=2,\ \gamma=1/2,\ (c_u,c_r,p)=(1,1/2,6)\), \((q(0),q(1))=(1,2)\), and equal probability for demands 0 and 2. Report the minimizing action and value for the given initial state \((3/4,1)\) and for the fresh state \((0,0)\).
