# 采用平方效用的无限期折扣部分可观测马尔可夫决策问题

## 决策场景与模型数据

控制者在各阶段 $n\in\mathbb N_0=\{0,1,2,\ldots\}$ 管理一个动态系统。第 $n$ 阶段，控制者掌握当前观测 $X_n$、此前所有观测以及自己采取过的动作，并在系统转移到下一对状态之前选择 $A_n$。状态分量 $Y_n$ 是隐藏的。阶段成本同时取决于观测、隐藏状态和动作，累计折扣成本也不可观测。控制者掌握模型数据，包括固定的初始观测 $X_0=x\in E_X$，以及 $Y_0$ 在 $E_Y$ 上的已知先验概率律 $Q_0$。先验允许零概率质量。

非空的可观测状态空间 $E_X$、非空的隐藏状态空间 $E_Y$ 和动作空间 $A$ 都是波兰空间的博雷尔子集。可行观测与动作的配对构成博雷尔图 $D\subseteq E_X\times A$，其中包含某个从 $E_X$ 到 $A$ 的可测映射的图。因此，对每个 $x\in E_X$，可行动作集 $D(x)=\{a\in A\mid (x,a)\in D\}$ 非空，并要求它是紧集。这里的上半连续条件要求，只要 $x_n\to x$ 且对所有正整数 $n$ 都有 $a_n\in D(x_n)$，动作序列就在 $D(x)$ 中至少有一个聚点。

阶段成本 $c(x,y,a)$ 在 $(x,a)\in D$、$y\in E_Y$ 的定义域上可测且连续。给定有限的统一成本界 $0<\underline c<\overline c$，整个定义域上均有 $\underline c\le c(x,y,a)\le\overline c$。折扣因子 $\beta$ 固定，满足 $0<\beta<1$。对所有 $u\in\mathbb R_+=[0,\infty)$ 取 $U(u)=u^2$。该效用在定义域上连续、严格递增且凸。

下一对状态的联合密度 $q(x',y'\mid x,y,a)$ 以 $E_X$ 上的 $\lambda$ 与 $E_Y$ 上的 $\nu$ 的乘积测度为参考，两者都是 $\sigma$ 有限测度。密度在其定义域上非负、可测、连续且有界。对每个可行的当前三元组 $(x,y,a)$，以该乘积测度在整个下一状态空间 $E_X\times E_Y$ 上对密度积分，所得积分值为一。密度允许取零，下一状态的两个分量可以相互依赖。记 $\mathcal B(\cdot)$ 为相应空间的博雷尔 $\sigma$ 代数。对 $B\in\mathcal B(E_X\times E_Y)$，联合转移核为 $Q(B\mid x,y,a)=\int_B q(x',y'\mid x,y,a)\,\lambda(dx')\nu(dy')$。对每个 $x'\in E_X$，将联合密度对下一隐藏状态积分，得到下一观测的密度 $q^X(x'\mid x,y,a)=\int_{E_Y}q(x',y'\mid x,y,a)\,\nu(dy')$。

## 可行策略与目标

控制者选择一套确定性的历史策略 $\sigma=(g_0,g_1,\ldots)\in\Pi$。历史空间采用博雷尔乘积结构，其中 $H_0=E_X$，对每个 $n\in\mathbb N=\{1,2,\ldots\}$ 有 $H_n=H_{n-1}\times A\times E_X$。历史 $h_n=(x_0,a_0,x_1,\ldots,a_{n-1},x_n)$ 包含 $n$ 个动作和 $n+1$ 个观测。$\Pi$ 由满足以下要求的所有规则序列组成。对每个 $n\in\mathbb N_0$，规则 $g_n:H_n\to A$ 必须可测，并且对每段 $h_n\in H_n$ 都满足 $g_n(h_n)\in D(x_n)$，预测概率为零的历史也适用。在实际路径上，$A_0=g_0(X_0)$，对 $n\in\mathbb N$ 有 $A_n=g_n(X_0,A_0,X_1,\ldots,A_{n-1},X_n)$。系统随后按 $Q(\cdot\mid X_n,Y_n,A_n)$ 生成下一对状态。

对历史策略 $\pi\in\Pi$ 和固定的初始状态对 $(x,y)\in E_X\times E_Y$，路径律 $\mathbb P^\pi_{xy}$ 从 $(X_0,Y_0)=(x,y)$ 出发，按 $\pi$ 的规则与转移核 $Q$ 生成路径，其中 $X_n$ 和 $Y_n$ 是状态坐标投影。初始隐藏状态按先验抽取时，路径律为 $\mathbb P^\pi_x(\cdot)=\int_{E_Y}\mathbb P^\pi_{xy}(\cdot)\,Q_0(dy)$。相应期望分别记为 $\mathbb E^\pi_{xy}$ 和 $\mathbb E^\pi_x$。

累计成本从 $S_0=0$ 开始。对每个 $n\in\mathbb N$，$S_n=\sum_{k=0}^{n-1}\beta^k c(X_k,Y_k,A_k)$ 计入截至第 $n-1$ 阶段的成本。第 $n$ 阶段给 $S_{n+1}$ 带来的增量为 $\beta^n c(X_n,Y_n,A_n)$。全期成本 $C=\lim_{n\to\infty}S_n$。

对每个 $x\in E_X$，控制者最小化全期折扣成本的平方期望，即 $J_\infty(x)=\inf_{\sigma\in\Pi}\mathbb E^\sigma_x[C^2]$。评价一套策略时，先沿每条路径累加各阶段的折扣成本，再把所得总额平方。对每个初始隐藏状态 $y$，在 $\mathbb P^\sigma_{xy}$ 下求该平方值的期望，再按 $Q_0$ 对这些期望求平均。所有初始隐藏状态共用同一套策略。
