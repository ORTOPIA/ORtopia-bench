# 带排空期限的储水库存折现成本最小化问题

以天为决策周期，记 \(n=0,1,\ldots\)。每天开始时，管理者观察存水量 \(x_n\in\mathbb R_+\) 和距上次排空的天数 \(t_n\in\mathbb Z_+=\{0,1,\ldots\}\)。先选 \(r_n\in\{0,1\}\)，取一表示全部排空，取零表示保留。然后选可连续取值的购水量 \(u_n\in\mathbb R_+\)。两项决策均可利用初始状态和此前的观测，作出时当天需求尚未揭晓。同一历史下，无论当天将出现哪种需求，都须先采取同一组决策。每日需求 \(w_n\in\mathbb R_+\) 为外生随机量，各天独立同分布。

给定 \((x_0,t_0)=(x,t)\)，在所有可行策略中最小化期望折现总成本，最优值记为 \(J(x,t)\)。

\[
\min\;\mathbb E\!\left[\sum_{n=0}^{\infty}\gamma^n\left(c_u u_n-p(\xi_n+u_n-w_n)^-+q(\tau_n)\big[\xi_n+u_n-(\xi_n+u_n-w_n)^+\big]+c_r x_n r_n\right)\right].
\]

对每个 \(n\ge0\)，须满足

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

定义 \(a^+=\max(a,0)\)，\(a^-=\min(a,0)\)。其中 \(c_u,c_r,p\ge0\) 分别是购水、排空和缺水的单位费用。非负单调不减函数 \(q:\mathbb R_+\to\mathbb R_+\) 给出排空决策生效后的单位用水健康代价。折现系数满足 \(0\le\gamma<1\)，首日权重为一。

容量 $C=c_{\max}\ge0$，期限 $k\ge1$ 为整数。初始存水量 $x_0\ge0$，$t_0\in\{0,\ldots,k\}$。当 $x_n>C$ 或 $t_n=k$ 时必须排空，未满足的需求不结转。
