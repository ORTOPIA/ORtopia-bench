# 采用平方效用的无限期折扣部分可观测马尔可夫决策问题

## 决策场景与模型数据

控制者在各阶段 $n\in\mathbb N_0=\{0,1,2,\ldots\}$ 管理一个动态系统。第 $n$ 阶段，控制者掌握当前观测 $X_n$、此前所有观测以及自己采取过的动作，并在系统转移到下一对状态之前选择 $A_n$。状态分量 $Y_n$ 是隐藏的。阶段成本同时取决于观测、隐藏状态和动作，累计折扣成本也不可观测。控制者掌握模型数据，包括固定的初始观测 $X_0=x\in E_X$，以及 $Y_0$ 在 $E_Y$ 上的已知先验概率律 $Q_0$。先验允许零概率质量。

非空的可观测状态空间 $E_X$、非空的隐藏状态空间 $E_Y$ 和动作空间 $A$ 都是波兰空间的博雷尔子集。可行观测与动作的配对构成博雷尔图 $D\subseteq E_X\times A$，其中包含某个从 $E_X$ 到 $A$ 的可测映射的图。因此，对每个 $x\in E_X$，可行动作集 $D(x)=\{a\in A\mid (x,a)\in D\}$ 非空，并要求它是紧集。这里的上半连续条件要求，只要 $x_n\to x$ 且对所有正整数 $n$ 都有 $a_n\in D(x_n)$，动作序列就在 $D(x)$ 中至少有一个聚点。

阶段成本 $c(x,y,a)$ 在 $(x,a)\in D$、$y\in E_Y$ 的定义域上可测且连续。给定有限的统一成本界 $0<\underline c<\overline c$，整个定义域上均有 $\underline c\le c(x,y,a)\le\overline c$。折扣因子 $\beta$ 固定，满足 $0<\beta<1$。在第 6.2 节的无限期凸效用模型中，本问题对所有 $u\in\mathbb R_+=[0,\infty)$ 取 $U(u)=u^2$。该效用在定义域上连续、严格递增且凸。

下一对状态的联合密度 $q(x',y'\mid x,y,a)$ 以 $E_X$ 上的 $\lambda$ 与 $E_Y$ 上的 $\nu$ 的乘积测度为参考，两者都是 $\sigma$ 有限测度。密度在其定义域上非负、可测、连续且有界。对每个可行的当前三元组 $(x,y,a)$，以该乘积测度在整个下一状态空间 $E_X\times E_Y$ 上对密度积分，所得积分值为一。密度允许取零，下一状态的两个分量可以相互依赖。记 $\mathcal B(\cdot)$ 为相应空间的博雷尔 $\sigma$ 代数。对 $B\in\mathcal B(E_X\times E_Y)$，联合转移核为 $Q(B\mid x,y,a)=\int_B q(x',y'\mid x,y,a)\,\lambda(dx')\nu(dy')$。对每个 $x'\in E_X$，将联合密度对下一隐藏状态积分，得到下一观测的密度 $q^X(x'\mid x,y,a)=\int_{E_Y}q(x',y'\mid x,y,a)\,\nu(dy')$。

## 可行策略与目标

控制者选择一套确定性的历史策略 $\sigma=(g_0,g_1,\ldots)\in\Pi$。历史空间采用博雷尔乘积结构，其中 $H_0=E_X$，对每个 $n\in\mathbb N=\{1,2,\ldots\}$ 有 $H_n=H_{n-1}\times A\times E_X$。历史 $h_n=(x_0,a_0,x_1,\ldots,a_{n-1},x_n)$ 包含 $n$ 个动作和 $n+1$ 个观测。$\Pi$ 由满足以下要求的所有规则序列组成。对每个 $n\in\mathbb N_0$，规则 $g_n:H_n\to A$ 必须可测，并且对每段 $h_n\in H_n$ 都满足 $g_n(h_n)\in D(x_n)$，预测概率为零的历史也适用。在实际路径上，$A_0=g_0(X_0)$，对 $n\in\mathbb N$ 有 $A_n=g_n(X_0,A_0,X_1,\ldots,A_{n-1},X_n)$。系统随后按 $Q(\cdot\mid X_n,Y_n,A_n)$ 生成下一对状态。

对历史策略 $\pi\in\Pi$ 和固定的初始状态对 $(x,y)\in E_X\times E_Y$，路径律 $\mathbb P^\pi_{xy}$ 从 $(X_0,Y_0)=(x,y)$ 出发，按 $\pi$ 的规则与转移核 $Q$ 生成路径，其中 $X_n$ 和 $Y_n$ 是状态坐标投影。初始隐藏状态按先验抽取时，路径律为 $\mathbb P^\pi_x(\cdot)=\int_{E_Y}\mathbb P^\pi_{xy}(\cdot)\,Q_0(dy)$。相应期望分别记为 $\mathbb E^\pi_{xy}$ 和 $\mathbb E^\pi_x$。

累计成本从 $S_0=0$ 开始。对每个 $n\in\mathbb N$，$S_n=\sum_{k=0}^{n-1}\beta^k c(X_k,Y_k,A_k)$ 计入截至第 $n-1$ 阶段的成本。第 $n$ 阶段给 $S_{n+1}$ 带来的增量为 $\beta^n c(X_n,Y_n,A_n)$。全期成本 $C=\lim_{n\to\infty}S_n$ 在每条路径上都属于 $[\underline c/(1-\beta),\overline c/(1-\beta)]$。

对每个 $x\in E_X$，控制者最小化全期折扣成本的平方期望，即 $J_\infty(x)=\inf_{\sigma\in\Pi}\mathbb E^\sigma_x[C^2]$。评价一套策略时，先沿每条路径累加各阶段的折扣成本，再把所得总额平方。对每个初始隐藏状态 $y$，在 $\mathbb P^\sigma_{xy}$ 下求该平方值的期望，再按 $Q_0$ 对这些期望求平均。所有初始隐藏状态共用同一套策略。每套策略的目标值及其下确界均介于 $C$ 的两个界各自的平方之间。

## 联合条件分布与嵌入状态转移

记 $\mathbb P(\cdot)$ 为相应空间上的博雷尔概率律集合。$\mathbb P_b(E_Y\times\mathbb R_+)$ 由坐标顺序为 $(y,s)$ 的联合律 $\mu$ 组成，每个联合律都满足 $\mu(E_Y\times[0,K])=1$，其中 $K=K(\mu)>0$ 有限，可以随联合律而变。将同一个联合律分别投影到隐藏状态与累计成本坐标，得到边缘分布 $\mu^Y$ 和 $\mu^S$。记 $\delta_r$ 为点 $r$ 处的狄拉克概率测度。

对 $x\in E_X$、$a\in D(x)$ 和隐藏状态律 $\mu\in\mathbb P(E_Y)$，观测预测核为 $Q^X(B\mid x,\mu,a)=\int_B\int_{E_Y}q^X(x'\mid x,y,a)\,\mu(dy)\lambda(dx')$，其中 $B\in\mathcal B(E_X)$。若当前给定的是联合律，则向 $Q^X$ 传入其隐藏状态边缘律 $\mu^Y$。

对 $x,x'\in E_X$、$a\in D(x)$、$\mu\in\mathbb P_b(E_Y\times\mathbb R_+)$ 和 $z\in\mathbb R_+$，更新 $\Psi(x,a,x',\mu,z)$ 将当前成本 $s$ 移到 $s+zc(x,y,a)$，并在更新后的成本处放置狄拉克质量。对下一隐藏状态 $y'$，以 $\nu$ 为参考测度，按 $q(x',y'\mid x,y,a)$ 加权。对任意 $B\in\mathcal B(E_Y\times\mathbb R_+)$，事件权重为 $\int_{E_Y\times\mathbb R_+}\int_{E_Y}\mathbf 1_B(y',s+zc(x,y,a))q(x',y'\mid x,y,a)\,\nu(dy')\,\mu(dy,ds)$。当分母 $\int_{E_Y}q^X(x'\mid x,y,a)\,\mu^Y(dy)$ 严格为正且有限时，将事件权重除以该分母，得到 $\Psi(x,a,x',\mu,z)(B)$。所得联合律属于 $\mathbb P_b(E_Y\times\mathbb R_+)$。分母为零或无穷大时，后验未定义。这两类观测集合在 $Q^X(\cdot\mid x,\mu^Y,a)$ 下的测度均为零。

对每个 $h_0\in H_0$，初始化 $\mu_0(\cdot\mid h_0)=Q_0\otimes\delta_0$。对每个 $n\in\mathbb N_0$、$h_n\in H_n$、$a\in D(x_n)$ 和 $x'\in E_X$，只要当前联合律与本次更新均有定义，就令 $\mu_{n+1}(\cdot\mid h_n,a,x')=\Psi(x_n,a,x',\mu_n(\cdot\mid h_n),\beta^n)$。第一次更新的尺度为一，每个当前隐藏状态 $y$ 对应的更新后成本为 $c(x_0,y,a)$。对每个 $x\in E_X$、$\pi\in\Pi$ 和 $n\in\mathbb N_0$，在实际历史上求得的 $\mu_n$ 是给定截至 $X_n$ 的观测及第 $n$ 阶段之前的动作后 $(Y_n,S_n)$ 的联合条件分布。这一关系在 $\mathbb P_x^\pi$ 下几乎处处成立。

嵌入状态空间为 $E=E_X\times\mathbb P_b(E_Y\times\mathbb R_+)\times(0,1]$，坐标依次为 $(x,\mu,z)$，联合律坐标采用弱收敛拓扑。初始嵌入状态为 $(x,Q_0\otimes\delta_0,1)$。每个嵌入状态的可行动作为 $D(x)$ 中的元素。给定 $a\in D(x)$，按 $Q^X(\cdot\mid x,\mu^Y,a)$ 生成 $x'$，再组成下一状态 $(x',\Psi(x,a,x',\mu,z),\beta z)$。对 $B\in\mathcal B(E)$，转移核 $\widetilde Q(B\mid x,\mu,z,a)$ 是下一状态落入 $B$ 的预测概率，在更新有定义的预测全测度集合上求取。嵌入模型的单阶段成本为零，终端成本 $V_0(x,\mu,z)=\int_{\mathbb R_+}U(s)\,\mu^S(ds)$ 是已累计成本的平方在 $\mu$ 下的期望。

## 精确贝尔曼刻画

$F$ 由满足 $f(x,\mu,z)\in D(x)$ 的可测映射 $f:E\to A$ 组成，可行性要求适用于每个嵌入状态。$\Pi^M$ 由嵌入马尔可夫策略 $\pi=(f_0,f_1,\ldots)$ 组成，要求每个 $n\in\mathbb N_0$ 的阶段规则 $f_n$ 都属于 $F$。各阶段重复使用同一条 $f$ 就得到平稳嵌入策略。导出的历史规则在第零阶段对每个 $x_0\in E_X$ 取 $g_0(x_0)=f_0(x_0,Q_0\otimes\delta_0,1)$，对 $n\in\mathbb N$ 且滤波有定义的历史取 $g_n(h_n)=f_n(x_n,\mu_n(\cdot\mid h_n),\beta^n)$。对其余历史，在 $x_n$ 处应用 $D$ 的可测选择映射来取得可行动作。这些历史的后验仍未定义。

$\mathcal C(E)$ 由 $E$ 上逐点满足 $v\ge V_0$ 的实值下半连续函数 $v$ 组成。对 $v\in\mathcal C(E)$，贝尔曼算子 $T$ 在每个 $(x,\mu,z)\in E$ 处，对各个 $a\in D(x)$ 的一步预测平均取下确界。该平均是在 $Q^X(dx'\mid x,\mu^Y,a)$ 下对 $v(x',\Psi(x,a,x',\mu,z),\beta z)$ 求得的。对 $f\in F$，算子 $T_f$ 使用动作 $a=f(x,\mu,z)$ 求同样的平均。两种平均均在预测全测度的更新定义域上求取。若 $f\in F$ 且 $T_fv=Tv$ 在整个 $E$ 上成立，则 $f$ 是 $v$ 的最小化规则。终端成本满足 $V_0\in\mathcal C(E)$，且对每个 $f\in F$ 都逐点满足 $T_fV_0\ge TV_0\ge V_0$。

对每个 $(x,\mu,z)\in E$ 和 $\sigma\in\Pi$，按联合律 $\mu(dy,ds)$ 取起始隐藏状态与已累计成本 $(y,s)$，使用路径律 $\mathbb P^\sigma_{xy}$ 评价全期策略价值 $V_{\infty\sigma}(x,\mu,z)$。沿每条路径，先将未来的全期折扣成本 $C$ 乘以 $z$，再把所得金额加到起始累计成本 $s$ 上，最后对整个和 $s+zC$ 求平方。求路径期望 $\mathbb E^\sigma_{xy}[(s+zC)^2]$ 后，再按 $(y,s)$ 的联合律求平均。对所有 $\sigma\in\Pi$ 取下确界，得到嵌入最优价值 $V_\infty(x,\mu,z)$。对平稳嵌入策略 $\pi=(f,f,\ldots)$，记 $V_f=V_{\infty\pi}$。

对 $\mu\in\mathbb P_b(E_Y\times\mathbb R_+)$ 和 $z\in[0,1]$，比较函数 $\underline b(\mu,z)$ 和 $\overline b(\mu,z)$ 分别在 $\mu^S(ds)$ 下对 $U(s+z\underline c/(1-\beta))$ 和 $U(s+z\overline c/(1-\beta))$ 求平均。每个函数都先计算未来各阶段持续支付相应成本界时的折扣总额，将该总额乘以 $z$ 后加到 $s$ 上，再应用 $U$。在上述假设下，定理 6.2 将 $V_\infty$ 刻画为 $\mathcal C(E)$ 中唯一在每个 $(x,\mu,z)\in E$ 上同时满足 $v(x,\mu,z)=(Tv)(x,\mu,z)$ 和 $\underline b(\mu,z)\le v(x,\mu,z)\le\overline b(\mu,z)$ 的函数 $v$。对每个 $x\in E_X$，原问题的价值为 $J_\infty(x)=V_\infty(x,Q_0\otimes\delta_0,1)$。

该定理给出达到最优值的选择规则 $f^*\in F$，使得 $T_{f^*}V_\infty=TV_\infty$ 在整个 $E$ 上成立。各阶段重复使用 $f^*$ 得到平稳且最优的嵌入策略。对每个 $n\in\mathbb N_0$ 和每段滤波有定义的历史 $h_n$，导出的规则为 $g_n^*(h_n)=f^*(x_n,\mu_n(\cdot\mid h_n),\beta^n)$。对其余历史，在最后一次观测处用可测可行选择映射补全动作。所得历史策略 $(g_0^*,g_1^*,\ldots)$ 在所有历史上均可行，并达到 $J_\infty(x)$。

## 有限次迭代及其极限

对 $n\in\mathbb N$、$\sigma\in\Pi$ 和 $(x,\mu,z)\in E$，有限期价值 $V_{n\sigma}(x,\mu,z)$ 是在 $\mu(dy,ds)$ 下对 $\mathbb E^\sigma_{xy}[U(s+zS_n)]$ 求得的平均。这里用 $U$ 对 $s$ 与经尺度 $z$ 缩放的前 $n$ 阶段折扣成本之和整体求平方。对 $\sigma\in\Pi$ 取下确界，得到 $V_n(x,\mu,z)$。对每个正整数 $n$，有 $V_n\in\mathcal C(E)$ 且 $V_n=TV_{n-1}=T^nV_0$。对嵌入策略 $\pi=(f_0,f_1,\ldots)\in\Pi^M$，其在 $E$ 上的有限期价值为 $V_{n\pi}=T_{f_0}\cdots T_{f_{n-1}}V_0$，其中先将 $T_{f_{n-1}}$ 作用于 $V_0$。当 $n\to\infty$ 时，在 $E$ 的每个状态上，$T^nV_0$ 和 $T^n\underline b$ 单调上升至 $V_\infty$，$T^n\overline b$ 则单调下降至同一极限。

对 $s_1,s_2\ge0$，凸效用满足 $U(s_1+s_2)\le U(s_1)+U'_+(s_1+s_2)s_2$，其中右导数非负且单调不减，对 $u\ge0$ 有 $U'_+(u)=2u$。对每个 $n\in\mathbb N$ 和 $(x,\mu,z)\in E$，由此得到的误差上界为 $\delta_n(\mu,z)=\frac{z\overline c\beta^n}{1-\beta}\int_{\mathbb R_+}U'_+\!\left(s+\frac{z\overline c}{1-\beta}\right)\,\mu^S(ds)$。积分外的因子是前 $n$ 个阶段之后剩余折扣成本乘以尺度 $z$ 后的上界。价值满足 $V_n(x,\mu,z)\le V_\infty(x,\mu,z)\le V_n(x,\mu,z)+\delta_n(\mu,z)$，且在每个固定的嵌入状态处都有 $\delta_n(\mu,z)\to0$。
