# 需求模型、定价决策与收入

**模型。** 设期限为 $T$，特征维数为 $d$，个人信息序列 $x_{1:T}$ 在定价前选定。一般模型未限定个人信息的维数或坐标范围。初始历史 $\mathcal F_0$ 为空，$\mathcal F_t=((x_j,y_j,p_j))_{j=1}^t$。第 $t$ 期先观察 $x_t$，再报出 $p_t\in[0,1]$，随后才观察 $y_t$。定价器使用当前个人信息和历史发布量。记 $\phi_t=\phi(x_t,p_t)$。对于支持集内的需求值 $y$，令 $z=\phi_t^\top\theta$，第 3 节的似然为 $q_\theta(y\mid\phi_t)=\exp\{\zeta[yz-m(z)]+h(y)\}$。环境采用固定且对策略隐藏的 $\theta^*$，条件需求均值为 $f(\phi_t^\top\theta^*)$，其中 $f=m'$。经营目标是 $\sup_\pi\mathbb E_\pi[\sum_{t=1}^T p_ty_t]$。

每条允许记录均须满足 $|y_t|\le B_Y<\infty$，并要求 $\sup_{x,p}\|\phi(x,p)\|_2\le1$、$\|\theta^*\|_2\le1$。函数 $f:\mathbb R\to[0,1]$ 连续可微且严格递增。有限常数 $K,G\ge1$ 满足 $1/K\le f'(z)\le K$（$|z|\le2$）及 $1/G\le\zeta\le G$。记 $H_t=(x_t,p_t,\mathcal F_{t-1})$、$\xi_t=y_t-f(\phi_t^\top\theta^*)$。需求过程满足同期独立性 $\phi_t\perp\xi_t$、条件中心化 $\mathbb E[\xi_t\mid x_t,p_t]=\mathbb E[\xi_t\mid H_t]=0$，以及对每个实数 $\lambda$ 成立的条件次高斯界 $\mathbb E[e^{\lambda\xi_t}\mid H_t]\le e^{\lambda^2s^2/2}$，其中 $s$ 有限。

**所选策略。** 探索期数为整数 $0\le T_0\le T$，估计次数上限 $D_\infty$ 为正整数，两对预算 $(\varepsilon_i,\delta_i)$ 均为正，$\rho\ge1$、$\gamma>0$。初始化 $(\Lambda,\widehat\theta,c)=(\rho I_d,0,0)$。令 $\delta'_2=\delta_2/(2D_\infty)$、$\varepsilon'_2=\varepsilon_2/[2\sqrt{2D_\infty\ln(1/\delta'_2)}]$。算法 1 保留根号外的因子 2，推论 3 的分配公式省去了该因子。在 $t\le T_0$ 时，理想机制独立抽取 $U_t\sim\mathrm{Uniform}[0,1]$ 作为报价。

整个期限共用一棵 PrivateCov 树。令 $k=\lceil\log_2T\rceil$、$\delta_c=\delta_1/(2k)$、$\varepsilon_c=\varepsilon_1/[2k\ln(1/\delta_c)]$、$\sigma^2=2\ln(1.25/\delta_c)/\varepsilon_c^2$。各层 $0\le\ell<k$ 的精确分块 $S_\ell$ 与含噪分块 $\widehat S_\ell$ 均初始化为零。对 $1\le j<T$，在第 $j$ 行交易结束后，取 $j$ 的最低非零二进制位的位置 $u$。先用低层原值计算 $S_u=\phi_j\phi_j^\top+\sum_{\ell<u}S_\ell$，清零低于 $u$ 的两组分块，再令 $\widehat S_u=S_u+W^j$。发布 $R_j=\sum_{\ell:\,\mathrm{bit}_\ell(j)=1}\widehat S_\ell$，对应的未扰动总量为 $\sum_{t\le j}\phi_t\phi_t^\top$。标量理想机制的节点扰动独立服从 $N(0,\sigma^2)$。

对每个 $n=T_0+1,\ldots,T$，读取 $R_{n-1}$，令 $A_n=R_{n-1}+\rho I_d$。用更新前的状态一次检查 $\det A_n>2\det\Lambda$ 和 $c<D_\infty$。两项均成立时执行拟合，并置 $(\Lambda,\widehat\theta,c)\leftarrow(A_n,\widehat\theta_n,c+1)$。否则沿用三个原值。拟合时令 $e=\varepsilon'_2$、$a=\delta'_2$、$B_1=(B_Y+1)G$、$B_2=KG$、$r=\max(\rho,2B_2/e)$、$\nu^2=B_1^2[8\ln(2/a)+4e]/e^2$。每次调用抽取一个 $w\sim N(0,\nu^2 I_d)$ 并在拟合期间固定。PrivateMLE 返回唯一的最小化解

$$\widehat\theta_n=\arg\min_{\|\theta\|_2\le2}\left\{\sum_{t=1}^{n-1}-\ln q_\theta(y_t\mid\phi_t)+\tfrac r2\|\theta\|_2^2+w^\top\theta\right\}.$$

使用已接受的状态，在 $[0,1]$ 上最大化 $S_n(p)=\min\{1,p f(\phi_n^\top\widehat\theta)+\gamma\sqrt{\phi_n^\top\Lambda^{-1}\phi_n}\}$。算法 1 印为 $\phi_n=\phi(x_n,p_n)$，并在选择 $p_n$ 前请求标为当期的协方差。算法 2 的 $R_n$ 已包含第 $n$ 行，而按字面传入期限 $n$ 时又只输出至 $R_{n-1}$。所选实现依第 6.1 节确定读取时点，第一次自适应报价使用 $R_{T_0}$，最后一次使用 $R_{T-1}$。报出 $p_T$ 后才观察 $y_T$。十个输入均有 $T_0\ge2$。论文允许 $T_0=0$，但未定义此时需要的 $R_0$。

**标量实例。** 每个实例的个人信息序列都取值于 $\{0,1/8,\ldots,1\}$ 并包含两个端点。此时 $d=1$，对任意报价有 $v_t=\phi(x_t,p)=(1+x_t)/2\in[1/2,1]$。取 $\zeta=1$、$h(0)=h(1)=0$、$m(z)=\ln(1+e^z)$、$f(z)=(1+e^{-z})^{-1}$。报价后重新抽样，得到 $y_t\sim\mathrm{Bernoulli}(\mu_t)$，其中 $\mu_t=f(v_t\theta^*)$。每期特征均已固定，因此满足同期特征与残差独立。可取 $B_Y=G=1$、$s=1/2$、$K=2+e^2+e^{-2}$。标量 $\Lambda$ 自正初值 $\rho$ 起仅在严格倍增时替换，故一直为正。于是 $S_n(p)=\min(1,a_np+b_n)$，其中 $a_n=f(v_n\widehat\theta)>0$、$b_n=\gamma |v_n|/\sqrt\Lambda$。 得分并列时取所有最大化价格中的最高价。

自由定价的知情基准为 $B=\sum_t\max_{0\le p\le1}p f(\phi(x_t,p)^\top\theta^*)$。路径实收金额为 $C=\sum_t p_ty_t$，可预测收入为 $Q=\sum_t p_t\mu_t$，路径遗憾为 $\Delta=B-Q$。

计算独立均匀探索下策略的期望收入、遗憾均值和方差，再与同样探索要求下的最高期望收入比较。

对每个种子重放完整的决策和观测历史，分别给出实际收入与期望基准。

**隐私。** 记 $D\sim_tD'$ 表示仅替换第 $t$ 条 $(x_t,y_t)$ 记录，其余记录相同。对每个可测集 $E\subseteq[0,1]^{T-t}$，预期差分隐私要求 $\Pr_D(p_{>t}\in E)\le e^\varepsilon\Pr_{D'}(p_{>t}\in E)+\delta$。论文的组合预算为 $(\varepsilon_1+\varepsilon_2,\delta_1+\delta_2)$。 求仅公开报价时的隐私保证，另报理想高斯扰动下内部汇总量的保证。按种子生成的诊断记录披露了购买结果和扰动。
