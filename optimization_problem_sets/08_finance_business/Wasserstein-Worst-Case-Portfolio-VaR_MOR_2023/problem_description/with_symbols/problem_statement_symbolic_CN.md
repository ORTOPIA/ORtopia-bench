# 高斯名义分布下的最坏情形风险价值

## 投资组合与决策顺序

投资组合风险分析人员需要在资产联合收益分布存在不确定性的情况下，评估既定配置的下行风险。设资产数 $K$ 为正整数，收益向量为 $\xi=(\xi_1,\ldots,\xi_K)\in\Xi=\mathbb R^K$，其中 $\xi_k$ 是第 $k$ 项资产的收益。固定组合 $w=(w_1,\ldots,w_K)$ 的权重满足 $w_k\ge0$（对所有 $k=1,\ldots,K$）和 $\sum_{k=1}^K w_k=1$，允许个别权重为零。组合损失为 $-w^\top\xi$。

名义收益分布为 $\nu=N(\bar\mu,\Sigma)$，其中 $\bar\mu\in\mathbb R^K$，$\Sigma$ 是对称的 $K$ 阶协方差矩阵，且对每个非零向量 $x\in\mathbb R^K$ 都有 $x^\top\Sigma x>0$。因此，$\nu$ 在 $\Xi$ 上处处具有正密度，资产收益可以相互依赖。基础范数 $\|\cdot\|$ 可以是 $\Xi$ 上的任意范数。对所有 $\xi,\zeta\in\Xi$，基础距离为 $d(\xi,\zeta)=\|\xi-\zeta\|$。尾部概率满足 $\alpha\in(0,1)$，Wasserstein 半径 $\theta$ 为正实数，运输阶数固定为 $p=1$。风险评估开始前，组合及上述输入均已知。收益实现之前，对手依据这些输入选定一个可行收益分布 $\mu$，整个过程中组合 $w$ 固定。

## 可行分布与风险目标

记 $\mathcal B(\Xi)$ 为博雷尔事件空间，$\mathcal P(\Xi)$ 为 $\Xi$ 上全体博雷尔概率分布。对任意有限实数阶数 $p\ge1$，矩空间 $\mathcal P_p(\Xi)$ 由满足有限矩条件的分布组成，即对某个参考状态 $\zeta^0\in\Xi$ 有 $\int_\Xi d^p(\xi,\zeta^0)\,\mu(d\xi)<\infty$。模糊集为 $\mathfrak M=\{\mu\in\mathcal P(\Xi):W_1(\mu,\nu)\le\theta\}$。候选分布可以含有原子或没有密度，距离可以等于半径。名义高斯分布具有有限一阶矩。由三角不等式，与 $\nu$ 之间存在有限成本耦合的候选分布也具有有限一阶矩，因此 $\mathfrak M$ 中的每个分布都属于 $\mathcal P_1(\Xi)$。

给定 $\mu,\nu\in\mathcal P_1(\Xi)$，$W_1(\mu,\nu)$ 是在博雷尔概率耦合 $\gamma\in\mathcal P(\Xi\times\Xi)$ 上取得的运输成本最小值，成本为 $\int_{\Xi\times\Xi}d(\xi,\zeta)\,\gamma(d\xi,d\zeta)$。第一坐标 $\xi$ 是目的状态，第二坐标 $\zeta$ 是名义起点。对于可测映射 $T:\Xi\to\Xi'$，推前分布给每个 $A\in\mathcal B(\Xi')$ 赋予其原像的概率，即 $T_\#\nu(A)=\nu(T^{-1}(A))$。将这一定义用于 $\gamma$ 和坐标投影 $\pi^i(\xi^1,\xi^2)=\xi^i$（$i\in\{1,2\}$），得到两条边缘分布约束。每个耦合对所有 $A\in\mathcal B(\Xi)$ 都必须满足 $\pi^1_\#\gamma(A)=\gamma(A\times\Xi)=\mu(A)$ 和 $\pi^2_\#\gamma(A)=\gamma(\Xi\times A)=\nu(A)$。将每个名义状态与自身配对得到 $W_1(\nu,\nu)=0$。

对分布 $\rho$ 下的实值损失 $Z$，严格风险价值定义为 $\VaR_\alpha^\rho[Z]=\inf\{t\in\mathbb R:\mathbb P_\rho\{Z<t\}>1-\alpha\}$。损失等于 $t$ 的情形排除在阈值事件之外，概率恰好等于 $1-\alpha$ 也达不到严格比较的要求。名义分布和所有候选分布均采用这一约定。分析人员先在每个可行分布下确定组合损失的严格风险价值，再取上确界，报告 $\VaR_\alpha^{\mathfrak M}(w)=\sup_{\mu\in\mathfrak M}\VaR_\alpha^\mu[-w^\top\xi]$。

## 最优值的精确标量刻画

名义损失分布 $\nu_w$ 是 $\nu$ 经组合损失映射 $\xi\mapsto-w^\top\xi$ 得到的推前分布。对每个 $s\in\mathbb R$，有 $\nu_w((-\infty,s))=\nu\{\xi\in\Xi:-w^\top\xi<s\}$。该分布为 $N(m,\sigma^2)$，均值为 $m=-w^\top\bar\mu$，标准差为 $\sigma=\sqrt{w^\top\Sigma w}>0$。其在 $\mathbb R$ 上的密度为 $\phi_{m,\sigma}(y)=\frac{1}{\sqrt{2\pi}\,\sigma}\exp\!\left(-\frac{(y-m)^2}{2\sigma^2}\right)$，因此 $\nu_w(dy)=\phi_{m,\sigma}(y)\,dy$。记 $\Phi$ 为标准正态累积分布函数，则名义风险价值为 $a=\VaR_\alpha^\nu[-w^\top\xi]=m+\sigma\Phi^{-1}(1-\alpha)$。名义损失严格低于 $a$ 的概率恰为 $1-\alpha$。

组合的对偶范数采用与运输成本相同的基础范数，其定义为 $\|w\|_*=\sup\{|w^\top\xi|:\xi\in\Xi,\ \|\xi\|=1\}>0$。构造运输方案时，可选取任意满足 $\|\xi_w^*\|=1$ 和 $w^\top\xi_w^*=\|w\|_*$ 的向量 $\xi_w^*\in\Xi$。

方程（41）的单个标量未知量取值于分支 $q\in[a,\infty)$。用名义损失密度对损失值 $y$ 到阈值 $q$ 的差额加权，并从 $a$ 积分到 $q$，得到 $f(q)=\int_a^q(q-y)\phi_{m,\sigma}(y)\,dy$，要求 $f(q)=\theta\|w\|_*$。在该分支上，$f$ 连续且严格递增，满足 $f(a)=0$，并且向上无界。方程有唯一解 $q_\star>a$，其值恰为 $\VaR_\alpha^{\mathfrak M}(w)$。

## 半空间概率与达到最坏情形的分布

对任意 $q\in\mathbb R$，令 $C_q=\{\zeta\in\Xi:-w^\top\zeta<q\}$。其边界 $\partial C_q$ 由损失恰好等于 $q$ 的状态构成。在 $\mathfrak M$ 中对损失严格低于 $q$ 的概率取下确界，等于对 $\mathbb E_\mu[\mathbb 1_{C_q}(\xi)]$ 取下确界。这个共同值可达到，等于 $\min_{\mu\in\mathfrak M}\mu(C_q)$。当 $q>a$ 时，将 $C_q$ 的名义概率降至 $1-\alpha$ 需要搬出 $\nu_w((-\infty,q))-(1-\alpha)$ 的概率质量。成本最低的构造把距离边界最近的这部分名义概率质量搬至 $\partial C_q$。

对 $C_q$ 内的名义起点 $\zeta$，记其损失为 $s=-w^\top\zeta$，并令 $\xi_\zeta=\zeta-\frac{q-s}{\|w\|_*}\xi_w^*$。目的状态满足 $-w^\top\xi_\zeta=q$，且是 $\Xi\setminus C_q$ 中离 $\zeta$ 最近的点之一。其距离为 $(q-s)/\|w\|_*=(q+w^\top\zeta)/\|w\|_*$。对偶范数给出单位基础距离所能引起的损失变化上界，选定的方向可达到该上界。

对 $q>a$ 和任意实数 $t<q$，把满足 $t\le-w^\top\zeta<q$ 的名义状态搬至各自的 $\xi_\zeta$，其余状态留在原处，由此得到 $\mu_t^q$。对于每个博雷尔事件 $A$，推前分布赋予它的概率是三组互不相交的起点状态的名义概率之和。这三组分别是 $A\cap C_t$、被搬移且目的状态落入 $A$ 的起点，以及 $A\cap(\Xi\setminus C_q)$。附录 C.2 将该运输公式写在名义完备化 $\mathcal B_\nu(\Xi)$ 上。当 $K\ge2$ 时，边界的名义测度为零，其中某些子集在搬移映射下的原像落在该完备化之外。模型中使用的分布定义在博雷尔事件上。

在 $\mu_t^q$ 下，$t\le a$ 时严格风险价值为 $q$，$t>a$ 时为 $a$。该分布与 $\nu$ 之间的 Wasserstein 距离随 $t$ 增大而单调不增。当 $t=a$ 时，距离为 $W_1(\mu_a^q,\nu)=\int_a^q\frac{q-s}{\|w\|_*}\,\nu_w(ds)=f(q)/\|w\|_*$。阈值取方程的根时，该距离恰为 $\theta$，且 $\mu_a^{q_\star}$ 达到外层上确界。

达到最坏情形的分布满足 $\mu_a^{q_\star}(C_{q_\star})=\nu(C_a)=1-\alpha$，因此在 $q_\star$ 及以下，半空间的最小概率均达不到严格比较的要求。对每个 $q>q_\star$，所有可行分布的风险价值都至多为 $q_\star$，因此各自赋予 $C_q$ 的概率都严格大于 $1-\alpha$。半空间概率的最小值可达到，所以该最小值也严格超过 $1-\alpha$。通过严格比较的阈值构成 $(q_\star,\infty)$，其下确界为 $q_\star$。第 4.3 节印出的最小值在这一严格约定下不存在。
