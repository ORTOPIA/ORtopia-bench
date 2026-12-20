# 高斯名义分布下的最坏情形风险价值

## 投资组合与决策顺序

投资组合风险分析人员需要在资产联合收益分布存在不确定性的情况下，评估既定配置的下行风险。设资产数 $K$ 为正整数，收益向量为 $\xi=(\xi_1,\ldots,\xi_K)\in\Xi=\mathbb R^K$，其中 $\xi_k$ 是第 $k$ 项资产的收益。固定组合 $w=(w_1,\ldots,w_K)$ 的权重满足 $w_k\ge0$（对所有 $k=1,\ldots,K$）和 $\sum_{k=1}^K w_k=1$，允许个别权重为零。组合损失为 $-w^\top\xi$。

名义收益分布为 $\nu=N(\bar\mu,\Sigma)$，其中 $\bar\mu\in\mathbb R^K$，$\Sigma$ 是对称的 $K$ 阶协方差矩阵，且对每个非零向量 $x\in\mathbb R^K$ 都有 $x^\top\Sigma x>0$。因此，$\nu$ 在 $\Xi$ 上处处具有正密度，资产收益可以相互依赖。基础范数 $\|\cdot\|$ 可以是 $\Xi$ 上的任意范数。对所有 $\xi,\zeta\in\Xi$，基础距离为 $d(\xi,\zeta)=\|\xi-\zeta\|$。尾部概率满足 $\alpha\in(0,1)$，Wasserstein 半径 $\theta$ 为正实数，运输阶数固定为 $p=1$。风险评估开始前，组合及上述输入均已知。收益实现之前，对手依据这些输入选定一个可行收益分布 $\mu$，整个过程中组合 $w$ 固定。

## 可行分布与风险目标

记 $\mathcal B(\Xi)$ 为博雷尔事件空间，$\mathcal P(\Xi)$ 为 $\Xi$ 上全体博雷尔概率分布。对任意有限实数阶数 $p\ge1$，矩空间 $\mathcal P_p(\Xi)$ 由满足有限矩条件的分布组成，即对某个参考状态 $\zeta^0\in\Xi$ 有 $\int_\Xi d^p(\xi,\zeta^0)\,\mu(d\xi)<\infty$。模糊集为 $\mathfrak M=\{\mu\in\mathcal P(\Xi):W_1(\mu,\nu)\le\theta\}$。候选分布可以含有原子或没有密度，距离可以等于半径。名义高斯分布具有有限一阶矩。

给定 $\mu,\nu\in\mathcal P_1(\Xi)$，$W_1(\mu,\nu)$ 是在博雷尔概率耦合 $\gamma\in\mathcal P(\Xi\times\Xi)$ 上取得的运输成本最小值，成本为 $\int_{\Xi\times\Xi}d(\xi,\zeta)\,\gamma(d\xi,d\zeta)$。第一坐标 $\xi$ 是目的状态，第二坐标 $\zeta$ 是名义起点。对于可测映射 $T:\Xi\to\Xi'$，推前分布给每个 $A\in\mathcal B(\Xi')$ 赋予其原像的概率，即 $T_\#\nu(A)=\nu(T^{-1}(A))$。将这一定义用于 $\gamma$ 和坐标投影 $\pi^i(\xi^1,\xi^2)=\xi^i$（$i\in\{1,2\}$），得到两条边缘分布约束。每个耦合对所有 $A\in\mathcal B(\Xi)$ 都必须满足 $\pi^1_\#\gamma(A)=\gamma(A\times\Xi)=\mu(A)$ 和 $\pi^2_\#\gamma(A)=\gamma(\Xi\times A)=\nu(A)$。

对分布 $\rho$ 下的实值损失 $Z$，严格风险价值定义为 $\operatorname{VaR}_\alpha^\rho[Z]=\inf\{t\in\mathbb R:\mathbb P_\rho\{Z<t\}>1-\alpha\}$。损失等于 $t$ 的情形排除在阈值事件之外，概率恰好等于 $1-\alpha$ 也达不到严格比较的要求。名义分布和所有候选分布均采用这一约定。目标是确定最坏情形风险价值 $\operatorname{VaR}_\alpha^{\mathfrak M}(w)=\sup_{\mu\in\mathfrak M}\operatorname{VaR}_\alpha^\mu[-w^\top\xi]$。
