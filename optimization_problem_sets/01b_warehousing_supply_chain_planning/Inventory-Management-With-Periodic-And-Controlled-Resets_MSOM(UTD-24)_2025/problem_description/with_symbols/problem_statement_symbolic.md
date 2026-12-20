# Discounted water inventory control with a flushing deadline

Decisionepochs are days \(n=0,1,\ldots\). Before acting, the manager observes stored water \(x_n\in\mathbb R_+\) and elapsed days \(t_n\in\mathbb Z_+=\{0,1,\ldots\}\). First choose \(r_n\in\{0,1\}\), where one flushes the entire tank and zero keeps it. Then choose a continuous purchase \(u_n\in\mathbb R_+\). Both decisions may use the initial state and past observations. The same decisions apply to every possible realization of today's as-yet unobserved demand \(w_n\). The disturbances \(w_n\in\mathbb R_+\) are exogenous and i.i.d.

Given \((x_0,t_0)=(x,t)\), minimize over admissible policies the expected discounted cost \(J(x,t)\).

\[
\min\;\mathbb E\!\left[\sum_{n=0}^{\infty}\gamma^n\left(c_u u_n-p(\xi_n+u_n-w_n)^-+q(\tau_n)\big[\xi_n+u_n-(\xi_n+u_n-w_n)^+\big]+c_r x_n r_n\right)\right].
\]

For every \(n\ge0\) impose

\[
\begin{aligned}
x_{n+1}&=(\xi_n+u_n-w_n)^+\\
t_{n+1}&=\tau_n+1\\
\xi_n&=x_n(1-r_n)\\
\tau_n&=t_n(1-r_n)\\
t_n&\le k\\
r_n&\in\{0,1\}\\
u_n&\in[0,c_{\max}-\xi_n].
\end{aligned}
\]

Here \(a^+=\max(a,0)\) and \(a^-=\min(a,0)\). The rates \(c_u,c_r,p\ge0\) apply per unit purchased, flushed and short, respectively. The nonnegative, nondecreasing function \(q:\mathbb R_+\to\mathbb R_+\) prices consumption at the post-decision age. The discount satisfies \(0\le\gamma<1\), with unit weight on day zero.

Capacity is $C=c_{\max}\ge0$, and the deadline $k\ge1$ is an integer. Initially $x_0\ge0$ and $t_0\in\{0,\ldots,k\}$. A flush is compulsory if $x_n>C$ or $t_n=k$. Unmet demand is lost.
