# 正补货提前期下的连续盘点布朗库存控制

库存管理者负责一个库存量持续随机波动的储存系统，可以在任意时刻 $t\ge0$ 发起补货或移出库存。每次补货在发起时计费，经过同一个固定且有限的提前期 $\ell>0$ 后到货。移出库存即时生效并计费。持有成本按实际在手库存连续计算，在手库存可以为负。本问题采用 Xu、Zhang 和 Zhang（2019）第 3.1 节式（2）至式（4）的连续时间、无限期模型。

## 数据与信息

管理者在控制开始前知道固定输入。典范样本空间为 $\Omega=C([0,\infty),\mathbb R)$。对每条路径 $\omega\in\Omega$ 和每个 $t\ge0$，坐标过程的取值为 $W_t(\omega)=\omega(t)$。全体坐标取值生成的西格玛代数为 $\mathcal F=\sigma(W_t:t\ge0)$。管理者在时刻 $t$ 决策时可以使用截至当时的全部观测，包括当前观测，对应的信息为 $\mathcal F_t=\sigma(W_s:0\le s\le t)$。

定义在 $(\Omega,\mathcal F)$ 上的布朗概率律 $\mathbb P$ 由漂移率 $\mu$ 和方差率 $\sigma^2$ 确定。在该概率律下，$W_0=0$ 几乎必然成立。对每一对 $0\le s<t$，增量 $W_t-W_s$ 与 $\mathcal F_s$ 独立，服从均值为 $(t-s)\mu$、方差为 $(t-s)\sigma^2$ 的正态分布。漂移率为有限实数，方差率有限且非负。给定的布朗运动定义未明确零方差的退化情形是否属于允许的输入。$\mathbb E$ 表示按 $\mathbb P$ 取期望。

有限的连续折现率 $\gamma>0$ 给出时刻 $t$ 的折现因子 $e^{-\gamma t}$。向上和向下调整的单位成本系数 $k^\uparrow$ 和 $k^\downarrow$ 均为固定的有限实数。对非负调整量 $\xi^\uparrow$ 和 $\xi^\downarrow$，按比例计收的费用为 $\phi(\xi^\uparrow,\xi^\downarrow)=k^\uparrow\xi^\uparrow+k^\downarrow\xi^\downarrow$。持有成本率 $h:\mathbb R\to[0,\infty)$ 为凸函数，分段二阶连续可微，且 $h(0)=0$。必须存在有限的 $M>0$，使得在 $h'$ 有定义的每一点均有 $|h'(x)|\le M$。

初始剖面 $\mathscr X=\mathscr X_0$ 在任何零时刻操作之前给定，可以是 $\mathbb D$ 中的任意元素。状态空间 $\mathbb D$ 由定义在 $[0,\infty)$ 上的实值函数 $f$ 组成。每个函数单调不减且右连续，在每个 $u>0$ 处有有限左极限，并对所有 $u\ge\ell$ 满足 $f(u)=f(\ell)$。剖面可以在 $\ell$ 处跳跃。$\mathscr X_0(0)$ 表示初始在手库存。如果用控制开始前的补货订单记录给定初始剖面，则 $\mathscr X_0(u)$ 在初始在手库存的基础上，加上截至 $u$ 应到货的在途补货量，包含恰在 $u$ 到货的数量。初始剖面也可以直接按 $\mathbb D$ 的定义以函数形式给定。零时刻发起的补货由策略记录。

## 决策与可容许性

管理者选择由典范路径上的两个实值累积过程组成的策略 $\pi=(Y^\uparrow,Y^\downarrow)$。$Y^\uparrow(t)$ 记录截至 $t$ 已发起的补货量，$Y^\downarrow(t)$ 记录截至 $t$ 已移出的库存量，两者均计入各自的零时刻操作。对每个 $t\ge0$ 和每个方向 $i\in\{\uparrow,\downarrow\}$，$Y^i(t)$ 必须对 $\mathcal F_t$ 可测。在每条控制路径上，对每个方向 $i$ 及所有 $0\le r\le t$，均须满足 $0\le Y^i(r)\le Y^i(t)$。包括负库存水平在内，任意库存水平下的移出操作均适用同样的可容许性条件。两个累积过程均无有限的逐点上界，在手库存也没有硬性上下界。

可容许策略集合 $\Pi$ 由满足上述条件且满足 $\mathbb E[\int_0^\infty e^{-\gamma t}(dY^\uparrow(t)+dY^\downarrow(t))]<\infty$ 的策略组成。该条件将两个方向的实际调整量按各自增量的发生时点折现后相加，计入零时刻增量，再对合计量取一次期望。即使各项成本均为零，该条件仍然适用。例如，当 $h\equiv0$ 且 $k^\uparrow=k^\downarrow=0$ 时，确定性控制 $Y^\uparrow(t)=e^{\gamma t}-1$、$Y^\downarrow(t)=0$ 的成本为零，但折现总增量为无穷。

## 库存演化

时刻 $t$ 的剖面 $\mathscr X_t$ 记录在手库存，以及各前瞻时长 $u$ 内应到货的累计补货量。在每条路径上，对每个 $t>0$ 和 $0\le u\le\ell$，有 $\mathscr X_t(u)=\mathscr X_0(t+u)+Y^\uparrow(t+u-\ell)-Y^\downarrow(t)+W_t$。对每个 $u>\ell$，取 $\mathscr X_t(u)=\mathscr X_t(\ell)$。在截止时刻 $r=t+u-\ell$ 处，$Y^\uparrow(r)$ 统计控制时域内截至 $r$ 发起的补货量，包含恰在截止时刻发起的补货。若 $r<0$，可计入的发起量为空，故取 $Y^\uparrow(r)=0$。若输入剖面中包含控制开始前发起的在途补货，这些数量通过 $\mathscr X_0(t+u)$ 计入。若 $r=0$，取零时刻实际发起的补货量 $Y^\uparrow(0)$。因此，对 $t>0$，在手库存为 $H_t=\mathscr X_t(0)=\mathscr X_0(t)+Y^\uparrow(t-\ell)-Y^\downarrow(t)+W_t$。

零时刻操作后的剖面为 $\Phi_{Y^\uparrow(0),Y^\downarrow(0)}(\mathscr X)$。对每个 $u\ge0$，其剖面值为 $\mathscr X(u)-Y^\downarrow(0)+Y^\uparrow(0)\mathbf 1_{\{u\ge\ell\}}$。因此 $H_0=\mathscr X(0)-Y^\downarrow(0)$，零时刻发起的补货从 $u=\ell$ 起计入剖面。

## 目标

给定初始剖面，管理者求策略成本的下确界 $C^*(\mathscr X)=\inf_{\pi\in\Pi}C(\mathscr X,\pi)$，其中 $C(\mathscr X,\pi)=\mathbb E[\int_0^\infty e^{-\gamma t}h(H_t)\,dt+\int_0^\infty e^{-\gamma t}(k^\uparrow\,dY^\uparrow(t)+k^\downarrow\,dY^\downarrow(t))]$。第一项积分沿每条路径连续累计持有成本，第二项在各调整增量发生时计费并按该时点折现。补货费用在发起时折现，零时刻的调整增量以折现因子一计入。最后对同一路径上的两类折现成本之和取期望。

始终不调整的策略可容许，且成本有限。若两个单位成本系数均非负，则零是 $C^*(\mathscr X)$ 的下界。在给定的取值域内，下确界可以为 $-\infty$。若 $h\equiv0$ 且某个单位成本系数为负，则沿该方向选取任意大的有限初始调整量，每项策略均可容许，成本可任意低。
