# 库存容量与调整幅度受限的长期平均成本控制带

制造商可以通过加急到货补充库存，也可以通过削减到货量降低库存。两次干预之间，库存随布朗运动波动。制造商事先选定三个实数水平 $q,Q,S$。当库存触及零时，将其补至 $q$。当库存触及 $S$ 时，将其减至 $Q$。目标是使持有库存和实施干预的长期平均总成本最低。在满足相同限制的所有可行非预见脉冲控制策略中，最优控制带可以达到这一最低成本。

## 输入数据与可行控制带

所有输入均为有限实数。仓储容量 $M$、单次常规增加量上限 $u$ 和单次常规减少量的幅度上限 $d$ 均严格为正，三者的相对大小可以任意。无干预库存的漂移为 $\mu\in\mathbb R$，单位时间方差为 $\sigma^2>0$。增加库存时收取固定费用 $K>0$，每增加一单位另收 $k\ge0$。减少库存时收取固定费用 $L>0$，每减少一单位另收 $\ell\ge0$。每单位库存的单位时间持有费用为 $h>0$。

在满足 $0<q\le Q<S\le M$、$q\le u$ 和 $s=S-Q\le d$ 的实数三元组中，最小化 $\operatorname{AC}(q,Q,S)$。下触发点的单次补充量为 $q$，上触发点的单次减少量为 $s>0$。两种干预都将库存调回控制带内部。两个重置水平可以重合，即 $q=Q$。上触发点也可以恰好达到容量，即 $S=M$。

## 决策信息与干预规则

取连续路径空间 $\Omega=C([0,\infty),\mathbb R)$，令 $X_t(\omega)=\omega(t)$，$\mathcal F=\sigma(X_t:t\ge0)$。对每个实数初始状态 $x$，在概率律 $\mathbb P_x$ 下，$X$ 是从 $x$ 出发、具有独立增量的布朗运动，漂移为 $\mu$，单位时间方差为 $\sigma^2$。相应的期望记为 $\mathbb E_x$。截至时刻 $t$，制造商观察到的历史由 $\mathcal F_t=\sigma(X_r:0\le r\le t)$ 表示。脉冲控制策略 $\varphi=\{(T_n,\xi_n):n\ge0\}$ 在这一信息流的离散停时 $T_n$ 实施干预。每次带符号调整量 $\xi_n$ 都须关于干预前的信息 $\mathcal F_{T_n-}$ 可测。

受控库存为 $Z_t=X_t+\sum_{\{n\ge0:T_n\le t\}}\xi_n$，其路径右连续，在每个正时刻都有左极限。截至时刻 $t$ 的最近一次干预编号为 $N(t)=\sup\{n\ge0:T_n\le t\}$。策略属于 $\mathcal P$ 的库存要求是，对每个 $x\ge0$，在 $\mathbb P_x$ 下，以概率一，所有 $t>0$ 的库存同时处于 $[0,M]$ 内。调整幅度限制还要求每个 $i\ge1$ 都满足 $-d\le\xi_i\le u$。

在 $T_0=0$ 时，若 $X_0\le0$，取 $\xi_0=q-X_0$。若 $0<X_0<S$，取 $\xi_0=0$。若 $X_0\ge S$，取 $\xi_0=Q-X_0$。初始调整免收干预费，也不受常规调整幅度限制。即使 $X_0>M$，这一初始规则仍然适用。

对每个 $n\ge1$，从上一次干预后的库存出发，加上此后的布朗运动增量。下一次干预发生在首次触及边界的时刻 $T_n=\inf\{t>T_{n-1}:Z(T_{n-1})+X_t-X_{T_{n-1}}\in\{0,S\}\}$。触及边界的库存水平是干预前的左极限 $Z(T_n^-)$。触及零时，制造商补入 $\xi_n=q$，干预后 $Z(T_n)=q$。触及 $S$ 时，取 $\xi_n=-s$，干预后 $Z(T_n)=Q$。

## 长期平均成本

时刻 $t$ 的持有成本率为 $hZ_t$。对常规调整，若 $\xi>0$，费用为 $\phi(\xi)=K+k\xi$。零调整的费用为 $\phi(0)=0$。若 $\xi<0$，费用为 $\phi(\xi)=L-\ell\xi$。对每个 $x\ge0$，以干预时刻计算的平均成本为 $\operatorname{AC}(x,\varphi)=\limsup_{n\to\infty}\mathbb E_x[\frac{\int_0^{T_n}hZ_t\,dt+\sum_{i=1}^n\phi(\xi_i)}{T_n}]$。先在每条路径上用累计成本除以该路径的经历时间，再取期望，最后取上极限。按确定性时长 $T>0$ 计算时，相应表达式为 $\operatorname{AC}(x,\varphi)=\limsup_{T\to\infty}\frac{1}{T}\mathbb E_x[\int_0^T hZ_t\,dt+\sum_{i=1}^{N(T)}\phi(\xi_i)]$。

固定任一可行控制带，其成本 $g=\operatorname{AC}(q,Q,S)$ 对所有 $x\ge0$ 均相同。用标量 $Z$ 表示平均库存，用 $\delta_0,\delta_S$ 分别表示在零和 $S$ 处实施常规干预的频率。目标函数为 $g=hZ+(K+kq)\delta_0+(L+\ell s)\delta_S$。库存及库存平方的平衡关系分别为 $\mu+q\delta_0-s\delta_S=0$ 和 $\sigma^2+2\mu Z+q^2\delta_0+(Q^2-S^2)\delta_S=0$。给定候选控制带后，按漂移是否为零确定目标函数中的各项。两个分支都有 $\beta=2\mu/\sigma^2$。

**非零漂移。** 当 $\mu\ne0$ 时，无论漂移为正还是为负，均令 $C=e^{-\beta q}-1$，$D=e^{-\beta S}-e^{-\beta Q}$。布朗运动的生成元为 $\Gamma f=(\sigma^2/2)f''+\mu f'$。取 $f(x)=e^{-\beta x}$ 时，$\Gamma f=0$。下、上触发点处的干预分别使 $f$ 改变 $C$ 和 $-D$。考察时段两端的函数值之差有界，除以时长后趋于零，因而 $C\delta_0-D\delta_S=0$。结合两项库存平衡关系，得到 $\delta_0=\frac{\mu D}{sC-qD}$、$\delta_S=\frac{\mu C}{sC-qD}$ 和 $Z=\frac{(S^2-Q^2)C-q^2D}{2(sC-qD)}-\frac{\sigma^2}{2\mu}$。因此，单位时间的干预成本为 $\frac{\mu((L+\ell s)C+(K+kq)D)}{sC-qD}$。由 $e^{-\beta x}$ 的严格凸性，区间 $[0,q]$ 与 $[Q,S]$ 上的割线斜率满足 $C/q<D/s$，所以即使 $q=Q$ 也有 $sC-qD<0$。

**零漂移。** 当 $\mu=0$ 时，单位时间内通过干预增加和减少的平均库存量相等，记为 $a=q\delta_0=s\delta_S$。库存平方的平衡关系给出 $(2S-s-q)a=\sigma^2$，其中 $2S-s-q=S+Q-q\ge S>0$。因此 $a=\frac{\sigma^2}{2S-s-q}$，$\delta_0=a/q$，$\delta_S=a/s$。取 $f(x)=x^3$，有 $\Gamma f(x)=3\sigma^2x$。由相应的平衡关系 $3\sigma^2Z+q^3\delta_0+(Q^3-S^3)\delta_S=0$，得到 $Z=\frac{3S^2-3Ss+s^2-q^2}{3(2S-s-q)}$。单位时间的增加费用和减少费用分别为 $((K/q)+k)a$ 和 $((L/s)+\ell)a$。因此，对每个可行控制带，零漂移分支两项干预费用中的共同系数 $\sigma_2$ 均满足 $\sigma_2=(2S-s-q)a=\sigma^2$。

对每个固定控制带，还可以用相对价值函数 $V\in C^2([0,S])$ 刻画同一成本 $g$。对所有 $0\le x\le S$，均有 $\Gamma V(x)-hx+g=0$。两条重置条件为 $V(0)=V(q)-K-kq$ 和 $V(S)=V(Q)-L-\ell s$。标量 $g=-\Gamma V(0)$ 唯一，$V$ 在相差一个加法常数的意义下唯一。

## 最优控制带的刻画

上述可行域和成本公式可用于评价任一候选控制带。确定最优控制带时，记 $\Delta=Q-q$，从而 $q=Q-\Delta$，$S=Q+s$。六个实数未知量为 $\lambda,\eta,\tau,s,\Delta,Q$，其中 $\lambda,\eta,\tau\ge0$，$s>0$，$0\le\Delta<Q$。三项上界 $S\le M$、$q\le u$、$s\le d$ 与互补条件 $\lambda(S-M)=0$、$\eta(u-Q+\Delta)=0$、$\tau(d-s)=0$ 同时成立。某项上界有余量时，对应乘子必为零。达到上界时，对应乘子也可以为零。

当 $\mu\ne0$ 时，在上述定义域内联立以下三式与互补条件，其唯一非负解确定最优控制带。由于 $\beta s\ne0$，分母中的因子 $1-e^{\beta s}$ 和 $1-e^{-\beta s}$ 均非零。

1. 单次减少量满足 $L-\tau d=-h\left(\frac{s^2(1+e^{\beta s})}{2\mu(1-e^{\beta s})}+\frac{s}{\beta\mu}\right)+\lambda\left(\frac{s}{1-e^{-\beta s}}-\frac{1}{\beta}\right)$。
2. 两个重置水平的间距满足 $k+\eta+\ell+\tau=-\frac{h\Delta}{\mu}+\left(\lambda+\frac{hs}{\mu}\right)\frac{e^{\beta\Delta}-1}{1-e^{-\beta s}}$。
3. 减少库存后的重置水平满足 $K-\eta u=\frac{hqs e^{\beta s}}{\mu(1-e^{\beta s})}+\frac{h(\Delta^2-Q^2)}{2\mu}+\left(\lambda+\frac{hs}{\mu}\right)\frac{e^{\beta Q}-e^{\beta\Delta}}{\beta(1-e^{-\beta s})}-q(\ell+\tau+k+\eta)-\frac{\lambda q}{1-e^{-\beta s}}$。

当 $\mu=0$ 时，最优性方程采用调整后的固定费用项 $L-\tau d$ 和 $K-\eta u$、调整后的比例费用项 $\ell+\tau$ 和 $k+\eta$，并保留容量乘子 $\lambda$。在相同定义域和互补条件下，这些替换给出以下三式。目标函数仍按原始收费标准计算每次常规干预的费用。

1. 单次减少量满足 $L-\tau d=\frac{hs^3}{6\sigma^2}+\frac{\lambda s}{2}$。
2. 两个重置水平的间距满足 $\ell+\tau+k+\eta=\frac{h(\Delta^2+\Delta s)}{\sigma^2}+\frac{\lambda\Delta}{s}$。
3. 减少库存后的重置水平满足 $K-\eta u=\frac{h(Q^3-\Delta^3)}{3\sigma^2}+\frac{hs(Q^2-\Delta^2)}{2\sigma^2}-q(\ell+\tau+k+\eta)+\frac{\lambda(Q^2-\Delta^2)}{2s}$。

## 如何读取求解结果

交付的三个库存水平共同确定一项可在无限期内执行的策略。库存触及零时补到下方重置水平，触及上方触发水平时减到上方重置水平。初始调整免收干预费用，也豁免两项调整量限制。从下一次触及边界起，每次调整均按原费用计价并受相应限额约束。

策略成本是执行这三个库存水平所产生的长期平均持有费和干预费，单位为费用除以时间。结果另列所有可行策略的最低平均成本所在的区间。绝对误差上界表示所给策略每单位时间最多比最优策略多花多少。

## 本批有限网格与连续原模型

本批实例将可选的控制带离散化，并保留原布朗运动、无限期平均成本和实际干预规则。六级、二十三级和一百零五级网格分别用于小、中、大实例。程序对每个候选带求出两个库存边界的长期干预频率，按原模型计算持有费与干预费，在允许的网格上选择最低成本。网格加密时，库存水平之间的可选间距随之缩小。

各实例目录的网格解文件 `grid_solution.json` 中的 `original_feasible_policy` 给出三个精确的分数坐标，`original_policy_cost_interval` 给出该可行策略的平均成本区间。连续控制带允许选择网格之间的水平，其最优值和参考策略保存在同目录的 `continuous_solution.json` 中。两种最优成本及其差额可以按实例在 `data_instances/reference_index.json` 中查询。
