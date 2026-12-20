# 无折扣无限时域部分可观测总成本马尔可夫决策过程

控制者负责运行一个物理状态无法直接观测的系统。每次决策前，控制者掌握初始状态分布、截至当前时点收到的信号，以及自己此前采取的动作，并可据此随机选择动作。动作会影响下一物理状态及转移后收到的信号。控制者希望使整个运行期的期望总成本最小。时域无限，所有成本均不折现。

## 数据、可观测信息与策略

隐藏状态空间 $\mathbb X$、观测空间 $\mathbb Y$ 和共用动作集合 $\mathbb A$ 各为某个波兰空间的博雷尔子集。对空间 $S$，记 $\mathcal B(S)$ 为其博雷尔 σ 代数，记 $\mathbb P(S)$ 为该 σ 代数上的概率测度集合。完整信念空间 $\mathbb P(\mathbb X)$ 配备弱拓扑及其博雷尔 σ 代数。任意可观测历史和任意信念下均可使用整个 $\mathbb A$。

给定的先验 $p\in\mathbb P(\mathbb X)$ 是收到初始信号前的状态分布。初始观测核 $Q_0(dy\mid x)$ 根据初始状态给出 $\mathbb Y$ 上的分布。转移核 $P(dx'\mid x,a)$ 根据当前状态和动作给出 $\mathbb X$ 上的下一状态分布。后续观测核 $Q(dy\mid a,x')$ 根据此前动作和转移后的状态给出 $\mathbb Y$ 上的分布。每个随机核对每个条件输入给出一个概率测度，且对每个博雷尔输出事件，其概率关于条件输入博雷尔可测。先验和随机核给出的概率可为零。单步成本 $c\colon\mathbb X\times\mathbb A\to[0,+\infty]$ 是博雷尔函数。折扣因子 $\alpha=1$，各时点成本的权重均为一。

在时点 $t=0,1,\ldots$，控制者使用历史 $h_t=(p,y_0,a_0,\ldots,y_{t-1},a_{t-1},y_t)$，其中 $h_0=(p,y_0)$。历史空间为 $\mathbb H_0=\mathbb P(\mathbb X)\times\mathbb Y$，且对 $t\geq1$，有 $\mathbb H_t=\mathbb H_{t-1}\times\mathbb A\times\mathbb Y$，均配备乘积博雷尔 σ 代数。决策是策略序列 $\pi=\{\pi_t\}_{t=0}^{\infty}$。可行类 $\Pi$ 包含满足以下条件的所有序列。对每个 $t$ 和每个 $h_t\in\mathbb H_t$，$\pi_t(\cdot\mid h_t)$ 必须是 $\mathbb A$ 上的概率测度。对每个 $t$ 和每个 $E\in\mathcal B(\mathbb A)$，$h_t\mapsto\pi_t(E\mid h_t)$ 必须在整个 $\mathbb H_t$ 上博雷尔可测。若每个时点和每段历史对应的动作分布都集中于单个动作，则该策略为非随机策略。

## 运行顺序与优化目标

先按 $p$ 抽取 $x_0$，再按 $Q_0(\cdot\mid x_0)$ 抽取 $y_0$，之后才选择第一个动作。每个时点 $t$，按 $\pi_t(\cdot\mid h_t)$ 抽取 $a_t$，并产生单步成本 $c(x_t,a_t)$。随后按 $P(\cdot\mid x_t,a_t)$ 抽取 $x_{t+1}$，再按 $Q(\cdot\mid a_t,x_{t+1})$ 抽取 $y_{t+1}$，并将 $(a_t,y_{t+1})$ 加入历史。各时点的物理状态始终隐藏。这些顺序抽取确定了轨迹概率律 $P_p^\pi$，定义在配备乘积博雷尔 σ 代数的 $(\mathbb X\times\mathbb Y\times\mathbb A)^\infty$ 上。记 $\mathbb E_p^\pi$ 为在该概率律下取期望。

给定先验 $p$，策略的目标值为 $V_1^\pi(p)=\mathbb E_p^\pi[\sum_{t=0}^{\infty}c(x_t,a_t)]$，即先累加所有时点的成本，再取期望。控制者在 $\Pi$ 中最小化该期望总成本，其下确界为 $V_1(p)=\inf_{\pi\in\Pi}V_1^\pi(p)$。策略目标值和下确界均可为 $+\infty$。若同一个策略对每个 $p\in\mathbb P(\mathbb X)$ 都达到相应的 $V_1(p)$，则称其为最优策略。过程无限持续，无终止时点、目标集合、停止规则、到达后成本条件或可达性要求。
