# 遍历盲随机博弈的精确一致值

两名玩家反复对同一系统作出运营决策，系统的实际状态对双方隐藏。玩家一希望最大化期望平均阶段收益，玩家二希望最小化同一个量。每个阶段开始前，双方都知道初始状态分布，并掌握按时间顺序记录的双方历史行动。双方同时选择本阶段的行动。实际状态、实际收益及系统的其他信号对双方均不可见。

## 博弈数据与阶段演化

博弈记为 $\Gamma=(\mathcal K,\mathcal I,\mathcal J,p,g)$。隐藏状态集 $\mathcal K$ 以及玩家一和玩家二的行动集 $\mathcal I$、$\mathcal J$ 均为有限非空集合。$\mathcal J$ 只有一个元素时，对应单玩家情形。对任意有限集 $\mathcal C$，$\Delta(\mathcal C)$ 表示该集合上的所有概率分布，每个坐标都是 $[0,1]$ 中的实数，且所有坐标之和为一。

对每个 $k\in\mathcal K$、$i\in\mathcal I$ 和 $j\in\mathcal J$，转移核给出后继状态分布 $p(k,i,j)\in\Delta(\mathcal K)$。取到后继状态 $k'\in\mathcal K$ 的概率为 $p(k'\mid k,i,j)=p(k,i,j)(k')$。对每个联合行动 $(i,j)$，构造行随机矩阵 $P(i,j)$，对任意 $k,k'\in\mathcal K$ 令 $[P(i,j)]_{k,k'}=p(k'\mid k,i,j)$，矩阵的行和列采用同一状态顺序。阶段收益表为 $g:\mathcal K\times\mathcal I\times\mathcal J\to[0,1]$。

给定初始信念 $b_1\in\Delta(\mathcal K)$，按 $K_1\sim b_1$ 抽取初始状态。初始信念和后继状态分布都允许含有零概率。每个正整数阶段 $m$，双方选择 $I_m\in\mathcal I$ 和 $J_m\in\mathcal J$，产生阶段收益 $G_m=g(K_m,I_m,J_m)$，再按 $p(K_m,I_m,J_m)$ 抽取 $K_{m+1}$。本阶段的联合行动随后成为双方都可观察的历史记录。

## 行为策略与对局概率

阶段 $m$ 开始前的公共历史为 $H_m=((I_1,J_1),\ldots,(I_{m-1},J_{m-1}))$，属于 $\mathcal H_m=(\mathcal I\times\mathcal J)^{m-1}$。第一阶段只有空历史，即 $(\mathcal I\times\mathcal J)^0=\{\emptyset\}$。策略空间 $\Sigma$ 包含从 $\bigcup_{m\ge1}\mathcal H_m$ 到 $\Delta(\mathcal I)$ 的所有映射 $\sigma$，策略空间 $\Pi$ 包含从同一历史集合到 $\Delta(\mathcal J)$ 的所有映射 $\pi$。在每条 $h_m\in\mathcal H_m$ 上，双方分别给各自的行动赋予概率 $\sigma(i\mid h_m)$ 和 $\pi(j\mid h_m)$。每项策略在每条历史上的行动概率之和为一，包括给定策略对以零概率到达的历史。行动概率可以为零。若某个行动集只有一个元素，则该行动在每条历史上的概率都为一。

在 $h_m$ 处，联合行动核给 $(i,j)$ 分配概率 $\sigma(i\mid h_m)\pi(j\mid h_m)$。该行动核与 $b_1$、$p$ 共同在无限对局空间 $\Omega=(\mathcal K\times\mathcal I\times\mathcal J)^{\mathbb N}$ 上诱导概率分布 $\mathbb P_{\sigma,\pi}^{b_1}$，相应的期望记为 $\mathbb E_{\sigma,\pi}^{b_1}$。对一条给定的有限轨迹，先取指定初始状态的概率，再对前 $N$ 个阶段逐一乘入所记录历史处的联合行动概率和指定后继状态的转移概率，即得该轨迹的概率。对每个正整数 $N$ 和每条 $h_N=((i_1,j_1),\ldots,(i_{N-1},j_{N-1}))\in\mathcal H_N$，公共历史的概率为 $\mathbb P_{\sigma,\pi}^{b_1}(H_N=h_N)=\prod_{m=1}^{N-1}\sigma(i_m\mid h_m)\pi(j_m\mid h_m)$，其中 $h_m$ 是第 $m$ 对行动前的历史前缀。$N=1$ 时空乘积为一，任一因子为零时该历史的概率为零。策略仍为这些历史指定行动概率，收益可直接根据轨迹概率计算。

## 转移数据的遍历性

对每个正整数 $n$ 和每条有序联合行动序列 $a^n=(a_1,\ldots,a_n)\in(\mathcal I\times\mathcal J)^n$，令位置 $m$ 的联合行动为 $a_m=(i_m,j_m)$，对应矩阵为 $P(a_m)=P(i_m,j_m)$。按时间顺序形成前向乘积 $T^n(a^n)=P(a_1)P(a_2)\cdots P(a_n)$。该乘积是行随机矩阵，行 $k$、列 $k'$ 的条目记为 $t^n_{k,k'}$。

对条目非负且每行之和为一的随机矩阵 $P=(p_{k,k'})_{k,k'\in\mathcal K}$，取遍历系数 $\tau_1(P)=\frac{1}{2}\max_{k,\bar k\in\mathcal K}\sum_{k'=1}^{|\mathcal K|}|p_{k,k'}-p_{\bar k,k'}|$，其中求和遍历按状态顺序排列的各列。也就是对每对矩阵行求对应条目差的绝对值之和，再取这些和的最大值的一半。该系数在这类随机矩阵的集合上连续，取值在 $[0,1]$ 内。它为零当且仅当各行相同，此时可写成 $P=\mathbf 1 b^\top$，其中 $b\in\Delta(\mathcal K)$，$\mathbf 1$ 为全一向量。对任意两个这样的随机矩阵 $P$ 和 $Q$，有 $\tau_1(PQ)\le\tau_1(P)\tau_1(Q)$。

转移数据须满足一致遍历条件。对每个 $\varepsilon>0$，存在整数 $n_0$，使每个满足 $n\ge n_0$ 的正整数长度 $n$ 和该长度下的每条联合行动序列 $a^n$ 都满足 $\tau_1(T^n(a^n))\le\varepsilon$。同一个 $n_0$ 适用于所有这些序列，包括在某对策略下出现概率为零的序列。所有公共历史仍属于策略的定义域。对一条固定的无限矩阵序列，弱遍历性是指对每个 $k,\bar k,k'\in\mathcal K$，差值 $t^n_{k,k'}-t^n_{\bar k,k'}$ 趋于零，等价于 $\tau_1(T^n)$ 趋于零。前向乘积的单个条目可以不收敛。

## 收益与精确一致值

对每个正整数评价期 $N\in\mathbb N^*$ 和每对策略 $(\sigma,\pi)\in\Sigma\times\Pi$，收益为 $\gamma_N^{b_1}(\sigma,\pi)=\mathbb E_{\sigma,\pi}^{b_1}(\frac{1}{N}\sum_{m=1}^{N}G_m)$，即先对前 $N$ 个阶段的收益取等权平均，再取期望。有限期值为 $v_N(b_1)=\max_{\sigma\in\Sigma}\min_{\pi\in\Pi}\gamma_N^{b_1}(\sigma,\pi)=\min_{\pi\in\Pi}\max_{\sigma\in\Sigma}\gamma_N^{b_1}(\sigma,\pi)$。按第一种次序，对玩家一的每项策略先在玩家二的策略中取最小收益，再对这些最小值取最大值。按第二种次序，对玩家二的每项策略先在玩家一的策略中取最大收益，再对这些最大值取最小值。

目标是确定给定初始信念下的 $v(b_1)$，其中 $v:\Delta(\mathcal K)\to[0,1]$ 满足两项一致保证。对每个 $b_1\in\Delta(\mathcal K)$ 和每个 $\varepsilon>0$，须存在策略对 $(\sigma^*,\pi^*)\in\Sigma\times\Pi$ 以及共同的正整数起点 $\bar n$，使得对每个满足 $N\ge\bar n$ 的正整数评价期，任意 $\pi\in\Pi$ 都有 $\gamma_N^{b_1}(\sigma^*,\pi)\ge v(b_1)-\varepsilon$，任意 $\sigma\in\Sigma$ 都有 $\gamma_N^{b_1}(\sigma,\pi^*)\le v(b_1)+\varepsilon$。策略对和起点可以依赖于 $b_1$ 和 $\varepsilon$。在所有符合条件的评价期内，两项保证都由同一对策略实现。收益保证的起点 $\bar n$ 和遍历条件的起点 $n_0$ 分别量化。每个满足条件的博弈都存在一致值，且当 $N$ 趋于无穷时，$v_N(b_1)$ 收敛到 $v(b_1)$。在同一个满足条件的博弈中，任意两个初始信念都满足 $v(b_1)=v(b'_1)$。

若请求精确阈值判定，给定 $x\in[0,1]$，判断 $v(b_1)>x$ 还是 $v(b_1)\le x$。等于阈值时归入后一种结果。该精确问题在一般情形下不可判定，即使限制为满足马尔可夫列条件的单玩家子类也是如此。在该子类中，每个行动矩阵 $P(i)$ 都至少有一列的条目全部严格为正，符合条件的列可以随 $i$ 而变化。另行定义的近似判定问题是可判定的。给定 $x\in[0,1]$ 和 $\varepsilon>0$，它区分 $v(b_1)>x+\varepsilon$ 与 $v(b_1)<x-\varepsilon$。当两个严格不等式均不成立时，包括间隔的边界，允许给出任一答案。
