# 无折扣无限时域部分可观测总成本马尔可夫决策过程

控制者负责运行一个物理状态无法直接观测的系统。每次决策前，控制者掌握初始状态分布、截至当前时点收到的信号，以及自己此前采取的动作，并可据此随机选择动作。动作会影响下一物理状态及转移后收到的信号。控制者希望使整个运行期的期望总成本最小。本问题采用 Feinberg、Kasyanov 和 Zgurovsky 在假设 (P) 下的部分可观测马尔可夫决策过程，取时域 $T=\infty$、折扣因子 $\alpha=1$，并给出与之精确等价的信念状态表述。

## 数据、可观测信息与策略

隐藏状态空间 $\mathbb X$、观测空间 $\mathbb Y$ 和共用动作集合 $\mathbb A$ 各为某个波兰空间的博雷尔子集。对空间 $S$，记 $\mathcal B(S)$ 为其博雷尔 σ 代数，记 $\mathbb P(S)$ 为该 σ 代数上的概率测度集合。完整信念空间 $\mathbb P(\mathbb X)$ 配备弱拓扑及其博雷尔 σ 代数。任意可观测历史和任意信念下均可使用整个 $\mathbb A$。

给定的先验 $p\in\mathbb P(\mathbb X)$ 是收到初始信号前的状态分布。初始观测核 $Q_0(dy\mid x)$ 根据初始状态给出 $\mathbb Y$ 上的分布。转移核 $P(dx'\mid x,a)$ 根据当前状态和动作给出 $\mathbb X$ 上的下一状态分布。后续观测核 $Q(dy\mid a,x')$ 根据此前动作和转移后的状态给出 $\mathbb Y$ 上的分布。每个随机核对每个条件输入给出一个概率测度，且对每个博雷尔输出事件，其概率关于条件输入博雷尔可测。先验和随机核给出的概率可为零。单步成本 $c\colon\mathbb X\times\mathbb A\to[0,+\infty]$ 是博雷尔函数。假设 (P) 要求成本非负，并允许 $\alpha\in[0,1]$。本问题取无折扣端点，各时点的成本权重均为一。

在时点 $t=0,1,\ldots$，控制者使用历史 $h_t=(p,y_0,a_0,\ldots,y_{t-1},a_{t-1},y_t)$，其中 $h_0=(p,y_0)$。历史空间为 $\mathbb H_0=\mathbb P(\mathbb X)\times\mathbb Y$，且对 $t\geq1$，有 $\mathbb H_t=\mathbb H_{t-1}\times\mathbb A\times\mathbb Y$，均配备乘积博雷尔 σ 代数。决策是策略序列 $\pi=\{\pi_t\}_{t=0}^{\infty}$。可行类 $\Pi$ 包含满足以下条件的所有序列。对每个 $t$ 和每个 $h_t\in\mathbb H_t$，$\pi_t(\cdot\mid h_t)$ 必须是 $\mathbb A$ 上的概率测度。对每个 $t$ 和每个 $E\in\mathcal B(\mathbb A)$，$h_t\mapsto\pi_t(E\mid h_t)$ 必须在整个 $\mathbb H_t$ 上博雷尔可测。若每个时点和每段历史对应的动作分布都集中于单个动作，则该策略为非随机策略。

## 运行顺序与优化目标

先按 $p$ 抽取 $x_0$，再按 $Q_0(\cdot\mid x_0)$ 抽取 $y_0$，之后才选择第一个动作。每个时点 $t$，按 $\pi_t(\cdot\mid h_t)$ 抽取 $a_t$，并产生单步成本 $c(x_t,a_t)$。随后按 $P(\cdot\mid x_t,a_t)$ 抽取 $x_{t+1}$，再按 $Q(\cdot\mid a_t,x_{t+1})$ 抽取 $y_{t+1}$，并将 $(a_t,y_{t+1})$ 加入历史。各时点的物理状态始终隐藏。这些顺序抽取确定了轨迹概率律 $P_p^\pi$，定义在配备乘积博雷尔 σ 代数的 $(\mathbb X\times\mathbb Y\times\mathbb A)^\infty$ 上。记 $\mathbb E_p^\pi$ 为在该概率律下取期望。

给定先验 $p$，策略的目标值为 $V_1^\pi(p)=\mathbb E_p^\pi[\sum_{t=0}^{\infty}c(x_t,a_t)]$，即先累加所有时点的成本，再取期望。控制者在 $\Pi$ 中最小化该期望总成本，其下确界为 $V_1(p)=\inf_{\pi\in\Pi}V_1^\pi(p)$。策略目标值和下确界均可为 $+\infty$。若同一个策略对每个 $p\in\mathbb P(\mathbb X)$ 都达到相应的 $V_1(p)$，则称其为最优策略。过程无限持续，无终止时点、目标集合、停止规则、到达后成本条件或可达性要求。无折扣截断值 $V_{T,1}^\pi(p)$ 只计入前 $T$ 个时点的成本，$T=0$ 时为零。由于成本非负，该截断值随 $T\to\infty$ 单调趋于 $V_1^\pi(p)$。

## 信念状态的构造

任取 $B\in\mathcal B(\mathbb X)$ 和 $C\in\mathcal B(\mathbb Y)$。对每个先验 $p$，初始状态与观测的联合概率为 $R_0(B\times C\mid p)=\int_B Q_0(C\mid x)p(dx)$，即按先验在 $B$ 上的原始质量对观测概率积分。初始观测的边缘分布为 $R'_0(C\mid p)=R_0(\mathbb X\times C\mid p)$。取以 $(p,y)\in\mathbb P(\mathbb X)\times\mathbb Y$ 为条件、在 $\mathbb X$ 上取值的博雷尔随机核 $H_0$，使任意 $p,B,C$ 都满足 $R_0(B\times C\mid p)=\int_C H_0(B\mid p,y)R'_0(dy\mid p)$。记后验测度为 $H_0(p,y)=H_0(\cdot\mid p,y)$。初始信念为 $z_0=H_0(p,y_0)$。对任意 $D\in\mathcal B(\mathbb P(\mathbb X))$，其分布 $q_0(p)$ 赋给 $D$ 的概率，等于使 $H_0(p,y)\in D$ 的观测 $y$ 在 $R'_0(\cdot\mid p)$ 下的概率。

对每个 $z\in\mathbb P(\mathbb X)$ 和 $a\in\mathbb A$，下一状态与观测的联合概率为 $R(B\times C\mid z,a)=\int_{\mathbb X}\int_B Q(C\mid a,x')P(dx'\mid x,a)z(dx)$。先按转移核在 $B$ 上的原始质量对观测概率积分，再按当前信念 $z$ 对各当前状态对应的结果取平均。下一观测的边缘分布为 $R'(C\mid z,a)=R(\mathbb X\times C\mid z,a)$。取以 $(z,a,y)\in\mathbb P(\mathbb X)\times\mathbb A\times\mathbb Y$ 为条件、在 $\mathbb X$ 上取值的联合博雷尔随机核 $H$，使任意 $z,a,B,C$ 都满足 $R(B\times C\mid z,a)=\int_C H(B\mid z,a,y)R'(dy\mid z,a)$。记 $H(z,a,y)=H(\cdot\mid z,a,y)$，则更新规则为 $z_{t+1}=H(z_t,a_t,y_{t+1})$。对任意博雷尔信念事件 $D$，信念转移概率 $q(D\mid z,a)$ 等于使 $H(z,a,y)\in D$ 的观测 $y$ 在 $R'(\cdot\mid z,a)$ 下的概率。

对固定的 $p$，初始后验只在 $R'_0(\cdot\mid p)$ 的零测集之外由上述等式确定。对固定的 $(z,a)$，下一后验只在 $R'(\cdot\mid z,a)$ 的零测集之外由上述等式确定。所选版本在整个定义域上都必须是博雷尔概率核。相应零测集上的取值对 $q_0(p)$ 和 $q$ 的贡献为零，因此这两个分布与版本选择无关。每个 $(z,a)$ 的信念单步成本是非负扩展实数积分 $\bar c(z,a)=\int_{\mathbb X}c(x,a)z(dx)$。即使某个零信念质量集合上的成本为正无穷，该集合对积分的贡献也为零。积分为 $+\infty$ 时保留该值。

## 信念历史策略与等价目标

在完全可观测模型 $(\mathbb P(\mathbb X),\mathbb A,q,\bar c)$ 中，控制者使用信念历史 $i_t=(z_0,a_0,\ldots,z_{t-1},a_{t-1},z_t)$，其中 $i_0=z_0$。历史空间 $I_t=\mathbb P(\mathbb X)\times(\mathbb A\times\mathbb P(\mathbb X))^t$ 配备乘积博雷尔 σ 代数。决策是策略序列 $\delta=\{\delta_t\}_{t=0}^{\infty}$。可行类 $\Delta$ 包含所有满足以下条件的序列。对每个 $t$ 和每个 $i_t\in I_t$，$\delta_t(\cdot\mid i_t)$ 必须是 $\mathbb A$ 上的概率测度。对每个 $t$ 和每个 $E\in\mathcal B(\mathbb A)$，$i_t\mapsto\delta_t(E\mid i_t)$ 必须在整个 $I_t$ 上博雷尔可测。

先按 $q_0(p)$ 抽取 $z_0$。每个时点按 $\delta_t(\cdot\mid i_t)$ 抽取 $a_t$，产生 $\bar c(z_t,a_t)$，再按 $q(\cdot\mid z_t,a_t)$ 抽取 $z_{t+1}$，并将 $(a_t,z_{t+1})$ 加入历史。若在原系统中执行 $\delta$，则先计算 $H_0(p,y_0)$，再用历史记载的动作及其后的信号按时间顺序应用 $H$，重建 $i_t(h_t)$。由此得到的策略 $\pi_t^\delta(\cdot\mid h_t)=\delta_t(\cdot\mid i_t(h_t))$ 在每段可观测历史上都有定义，且属于 $\Pi$。

记 $\mathbb E_{q_0(p)}^\delta$ 为在信念状态过程下取期望。信念状态模型从零时点起累加 $\bar c$，并在 $\Delta$ 中最小化其期望总和。对每个先验，$\bar v_1(q_0(p))=\inf_{\delta\in\Delta}\mathbb E_{q_0(p)}^\delta[\sum_{t=0}^{\infty}\bar c(z_t,a_t)]=V_1(p)$。信念状态表述的目标值同样允许 $+\infty$。
