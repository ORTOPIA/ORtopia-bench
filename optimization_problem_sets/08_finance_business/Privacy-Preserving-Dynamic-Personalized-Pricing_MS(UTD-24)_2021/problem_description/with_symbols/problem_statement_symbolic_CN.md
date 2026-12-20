# 具有隐私约束的动态个性化定价

**模型。** 设期限为 $T$，特征维数为 $d$，个人信息序列 $x_{1:T}$ 在定价前选定。单品库存充足。初始历史 $\mathcal F_0$ 为空，$\mathcal F_t=((x_j,y_j,p_j))_{j=1}^t$。第 $t$ 期先观察 $x_t$，再报出 $p_t\in[0,1]$，随后才观察 $y_t$。定价器使用当前个人信息和历史发布量。记 $\phi_t=\phi(x_t,p_t)$。对于支持集内的需求值 $y$，令 $z=\phi_t^\top\theta$，似然为 $q_\theta(y\mid\phi_t)=\exp\{\zeta[yz-m(z)]+h(y)\}$。环境采用固定且对策略隐藏的 $\theta^*$，条件需求均值为 $f(\phi_t^\top\theta^*)$，其中 $f=m'$。经营目标是最大化期望总收入 $\mathbb E[\sum_{t=1}^T p_ty_t]$。

每条允许记录均须满足 $|y_t|\le B_Y<\infty$，并要求 $\sup_{x,p}\|\phi(x,p)\|_2\le1$、$\|\theta^*\|_2\le1$。函数 $f:\mathbb R\to[0,1]$ 连续可微且严格递增。有限常数 $K,G\ge1$ 满足 $1/K\le f'(z)\le K$（$|z|\le2$）及 $1/G\le\zeta\le G$。记 $H_t=(x_t,p_t,\mathcal F_{t-1})$、$\xi_t=y_t-f(\phi_t^\top\theta^*)$。需求过程满足同期独立性 $\phi_t\perp\xi_t$、条件中心化 $\mathbb E[\xi_t\mid x_t,p_t]=\mathbb E[\xi_t\mid H_t]=0$，以及对每个实数 $\lambda$ 成立的条件次高斯界 $\mathbb E[e^{\lambda\xi_t}\mid H_t]\le e^{\lambda^2s^2/2}$，其中 $s$ 有限。

**待评估的定价规则。** 探索期数为整数 $0\le T_0\le T$，估计次数上限 $D_\infty$ 为正整数，两对预算 $(\varepsilon_i,\delta_i)$ 均为正，$\rho\ge1$、$\gamma>0$。初始化 $(\Lambda,\widehat\theta,c)=(\rho I_d,0,0)$。令 $\delta'_2=\delta_2/(2D_\infty)$、$\varepsilon'_2=\varepsilon_2/[2\sqrt{2D_\infty\ln(1/\delta'_2)}]$。在 $t\le T_0$ 时，理想机制独立抽取 $U_t\sim\mathrm{Uniform}[0,1]$ 作为报价。

整个期限共用一棵用于累计特征外积的树。令 $k=\lceil\log_2T\rceil$、$\delta_c=\delta_1/(2k)$、$\varepsilon_c=\varepsilon_1/[2k\ln(1/\delta_c)]$、$\sigma^2=2\ln(1.25/\delta_c)/\varepsilon_c^2$。各层 $0\le\ell<k$ 的精确分块 $S_\ell$ 与含噪分块 $\widehat S_\ell$ 均初始化为零。对 $1\le j<T$，在第 $j$ 期交易结束后，取 $j$ 的最低非零二进制位的位置 $u$。先用低层原值计算 $S_u=\phi_j\phi_j^\top+\sum_{\ell<u}S_\ell$，清零低于 $u$ 的两组分块，再令 $\widehat S_u=S_u+W^j$。发布 $R_j=\sum_{\ell:\,\mathrm{bit}_\ell(j)=1}\widehat S_\ell$，对应的未扰动总量为 $\sum_{t\le j}\phi_t\phi_t^\top$。各次扰动 $W^j$ 为对称高斯矩阵，对应的对称元素相等，不同的无序指标对和时期的扰动独立，边缘分布为 $N(0,\sigma^2)$。若 $T_0=0$，首期报价所需的 $R_0$ 未指定。

对每个 $n=T_0+1,\ldots,T$，读取 $R_{n-1}$，令 $A_n=R_{n-1}+\rho I_d$。用更新前的状态一次检查 $\det A_n>2\det\Lambda$ 和 $c<D_\infty$。两项均成立时执行拟合，并置 $(\Lambda,\widehat\theta,c)\leftarrow(A_n,\widehat\theta_n,c+1)$。否则沿用三个原值。拟合时令 $e=\varepsilon'_2$、$a=\delta'_2$、$B_1=(B_Y+1)G$、$B_2=KG$、$r=\max(\rho,2B_2/e)$、$\nu^2=B_1^2[8\ln(2/a)+4e]/e^2$。每次调用抽取一个 $w\sim N(0,\nu^2 I_d)$ 并在拟合期间固定。新估计为

$$\widehat\theta_n=\arg\min_{\|\theta\|_2\le2}\left\{\sum_{t=1}^{n-1}-\ln q_\theta(y_t\mid\phi_t)+\tfrac r2\|\theta\|_2^2+w^\top\theta\right\}.$$

使用已接受的状态，在 $[0,1]$ 上最大化 $S_n(p)=\min\{1,p f(\phi_n^\top\widehat\theta)+\gamma\sqrt{\phi_n^\top\Lambda^{-1}\phi_n}\}$。此处 $\phi_n=\phi(x_n,p_n)$，其中 $p_n$ 为当期报价。

在 $T_0\ge 2$、$d=1$、个人信息为标量、$\phi(x,p)=(1+x)/2$ 且 $f(z)=1/(1+e^{-z})$ 的情形下，若有多个报价达到最高得分，取其中最高的报价。

**隐私。** 记 $D\sim_tD'$ 表示仅替换第 $t$ 条 $(x_t,y_t)$ 记录，其余记录相同。对每个可测集 $E\subseteq[0,1]^{T-t}$，预期差分隐私要求 $\Pr_D(p_{>t}\in E)\le e^\varepsilon\Pr_{D'}(p_{>t}\in E)+\delta$。以 $\varepsilon=\varepsilon_1+\varepsilon_2$、$\delta=\delta_1+\delta_2$ 为总预算，按给定规则逐期确定报价 $p_1,\ldots,p_T$，考察期望总收入及后续公开报价的隐私保证。
