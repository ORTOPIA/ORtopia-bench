# 多阶段随机故障下的配电网运行与储能容量规划

本问题采用澄清后的多阶段递推：区分已观察事故与下一事故，固定给定初始电量，按物理边方向计算带符号净潮流，并在越过规划期时直接令续期价值为零。这些约定公开说明原式歧义的处理，不宣称原文无歧义。

径向电网的母线、物理线路、发电机和电池集合分别为 $\mathcal N,\mathcal E,\mathcal G,\mathcal B$。$\mathcal G_i,\mathcal B_i$ 是位于母线 $i$ 的设备；$\mathcal T=\{1,\ldots,T\}$，$T$ 为正整数。每个 $\omega\in\Omega$ 指定一条线路或一台发电机故障。$\mathcal L_b$ 包含电池 $b$ 的全部效率仿射片。

给定参数包括：需求 $d_{it}^p,d_{it}^q$；线路电阻、电抗和视在容量 $R_{ij},X_{ij},W_{ij}$；电压平方界 $\underline V_i,\bar V_i$；机组有功和无功界 $\underline s_g^p,\bar s_g^p,\underline s_g^q,\bar s_g^q$ 及爬坡界 $R_g^D,R_g^U$；电池电量界 $\bar I_b$、视在容量界 $\bar u_b$、初始电量 $w_b^{\mathrm{initial}}$、效率系数 $\alpha_b^\ell,\beta_b^\ell$、正时段长度 $\Delta_t$；投资成本 $c_b^B$、线性与二次发电成本 $c_{g,1},c_{g,2}$、失配系数 $c^l$；恢复期 $\tau^\omega$、概率和有限放松系数 $M$。上下界按设备给定；恢复期为非负整数；$c^l$ 与 $M$ 不另加正值条件或充分放松界。原文没有给出电量上限估算的通用公式，故将其作为给定输入。

连续决策 $s^p,s^q$ 是机组出力，$P,Q$ 是线路带符号潮流，$V$ 是电压平方，$w$ 是电量，$y$ 是损耗前电池有功输出，$z^p,z^q$ 是实际输出。$u$ 是视在功率容量投资；$L^{p+},L^{p-},L^{q+},L^{q-}$ 是四类非负失配。变量符号和界限恰为下列各式所示；线路流、$y,z^p,z^q$ 不加额外符号限制。上帽表示子问题继承的固定状态，点下标收集对应设备分量。每个历史均保留开始至 $T$ 的完整运行变量，但其计划只实施到下一事故之前。

等待时长 $d\in\{1,\ldots,T\}$ 与下一事故独立：$p_d^\omega=p_d p^\omega$，两种边缘概率各自非负、总和为一。相对于可开始等待的时点，其分布不再依赖更早历史。给定进入状态后，续期价值不依赖更早事故及决策。故障指示 $B_{ijt}^\omega,B_{gt}^\omega$ 由当前场景固定：被选中的部件在 $t_D,\ldots,t_D+\tau^\omega$（含两端，且仅取规划期内时段）为一，其余为零。恢复期为零仍表示发生当期停运。

原式数据前提为 $\underline s_g^p=0$、$c_{g,2}\ge0$，且每台电池至少有一片满足 $\beta_b^\ell=0$。全部效率不等式同时成立，采用曲线下方的松弛，不选择单片或强制曲线等式。进入机组有功、电量和容量分别属于原机组区间、$[0,\bar I_b]$ 和 $[0,\bar u_b]$，不再乘新故障可用性。原文相对内部非空条件用于价值函数理论，不作为额外运行约束。成本及爬坡式不另乘 $\Delta_t$。

以下保留全部运行公式；最后的 $C$ 式给出每一实施段的运行费用。

## 第一阶段正常运行模型（1）
$$
\begin{aligned}
z^*=\min\ &\sum_{b\in\mathcal B}c_b^B u_b+\sum_{t=1}^{T}\sum_{\omega\in\Omega}p_t^\omega\Bigl[C_{1,t}(s^p,L^{p+},L^{p-},L^{q+},L^{q-})\\
&\hspace{43mm}+f_{1+t}^\omega(s_{\cdot t}^p,w_{\cdot t},u)\Bigr].
\end{aligned}\tag{1a}
$$
满足以下约束：
$$
\begin{aligned}
\sum_{b\in\mathcal B_i}z_{bt}^p+\sum_{g\in\mathcal G_i}s_{gt}^p-d_{it}^p+L_{it}^{p+}-L_{it}^{p-}&=\sum_{ij\in\mathcal E}P_{ijt} &&\forall i\in\mathcal N,\ t\in\mathcal T,
\end{aligned}\tag{1b}
$$

$$
\begin{aligned}
\sum_{b\in\mathcal B_i}z_{bt}^q+\sum_{g\in\mathcal G_i}s_{gt}^q-d_{it}^q+L_{it}^{q+}-L_{it}^{q-}&=\sum_{ij\in\mathcal E}Q_{ijt} &&\forall i\in\mathcal N,\ t\in\mathcal T,
\end{aligned}\tag{1c}
$$

$$
\begin{aligned}
(P_{ijt})^2+(Q_{ijt})^2&\leq W_{ij}^2 &&\forall ij\in\mathcal E,\ t\in\mathcal T,
\end{aligned}\tag{1d}
$$

$$
\begin{aligned}
V_{jt}&=V_{it}-2(R_{ij}P_{ijt}+X_{ij}Q_{ijt}) &&\forall ij\in\mathcal E,\ t\in\mathcal T,
\end{aligned}\tag{1e}
$$

$$
\begin{aligned}
R_g^D\leq s_{gt}^p-s_{g,t-1}^p&\leq R_g^U &&\forall g\in\mathcal G,\ t=2,\ldots,T,
\end{aligned}\tag{1f}
$$

$$
\begin{aligned}
\underline{s}_g^p\leq s_{gt}^p&\leq\bar{s}_g^p &&\forall g\in\mathcal G,\ t\in\mathcal T,
\end{aligned}\tag{1g}
$$

$$
\begin{aligned}
\underline{s}_g^q\leq s_{gt}^q&\leq\bar{s}_g^q &&\forall g\in\mathcal G,\ t\in\mathcal T,
\end{aligned}\tag{1h}
$$

$$
\begin{aligned}
\underline V_i\leq V_{it}&\leq\bar V_i &&\forall i\in\mathcal N,\ t\in\mathcal T,
\end{aligned}\tag{1i}
$$

$$
\begin{aligned}
w_{bt}&=w_{b,t-1}-y_{bt}\Delta_t &&\forall b\in\mathcal B,\ t\in\mathcal T,
\end{aligned}\tag{1j}
$$

$$
\begin{aligned}
(z_{bt}^p)^2+(z_{bt}^q)^2&\leq u_b^2 &&\forall b\in\mathcal B,\ t\in\mathcal T,
\end{aligned}\tag{1k}
$$

$$
\begin{aligned}
z_{bt}^p&\leq\alpha_b^\ell y_{bt}+\beta_b^\ell &&\forall b\in\mathcal B,\ \ell\in\mathcal L_b,\ t\in\mathcal T,
\end{aligned}\tag{1l}
$$

$$
\begin{aligned}
0\leq w_{bt}&\leq\bar I_b &&\forall b\in\mathcal B,\ t\in\mathcal T,
\end{aligned}\tag{1m}
$$

$$
\begin{aligned}
0\leq u_b&\leq\bar u_b &&\forall b\in\mathcal B,
\end{aligned}\tag{1n}
$$

$$
\begin{aligned}
L_{it}^{p+},L_{it}^{p-},L_{it}^{q+},L_{it}^{q-}&\geq0 &&\forall i\in\mathcal N,\ t\in\mathcal T.
\end{aligned}\tag{1o}
$$

## 事故条件下的续期模型（2）
在时刻 $t_D$ 已观察到事故 $\bar\omega$，记 $j_d=t_D+\tau^{\bar\omega}+d$。当前已发生事故与下一事故分别使用独立的索引：
$$
\begin{aligned}
f_{t_D}^{\bar\omega}(\hat s,\hat w,\hat u)=\min\ 
\sum_{d=1}^{T}\sum_{\omega'\in\Omega}p_d p^{\omega'}
\bigl[C_{t_D,\min(j_d-1,T)}+\mathcal F_{j_d}^{\omega'}\bigr],\\
\mathcal F_{j}^{\omega'}=
\begin{cases}f_j^{\omega'}(s_{\cdot,j-1}^p,w_{\cdot,j-1},u),&j\leq T,\\
0,&j>T.\end{cases}
\end{aligned}\tag{2a}
$$
不访问规划期以外的状态。以下条件约束中的 $\omega=\bar\omega$ 表示当前已发生的事故。
满足以下约束：
$$
\begin{aligned}
\sum_{b\in\mathcal B_i}z_{bt}^p+\sum_{g\in\mathcal G_i}s_{gt}^p-d_{it}^p+L_{it}^{p+}-L_{it}^{p-}&=\sum_{ij\in\mathcal E}P_{ijt} &&\forall i\in\mathcal N,\ t=t_D,\ldots,T,
\end{aligned}\tag{2b}
$$

$$
\begin{aligned}
\sum_{b\in\mathcal B_i}z_{bt}^q+\sum_{g\in\mathcal G_i}s_{gt}^q-d_{it}^q+L_{it}^{q+}-L_{it}^{q-}&=\sum_{ij\in\mathcal E}Q_{ijt} &&\forall i\in\mathcal N,\ t=t_D,\ldots,T,
\end{aligned}\tag{2c}
$$

$$
\begin{aligned}
(P_{ijt})^2+(Q_{ijt})^2&\leq(1-B_{ijt}^{\omega})W_{ij}^2 &&\forall ij\in\mathcal E,\ t=t_D,\ldots,T,
\end{aligned}\tag{2d}
$$

$$
\begin{aligned}
V_{jt}-V_{it}&\leq-2(R_{ij}P_{ijt}+X_{ij}Q_{ijt})+B_{ijt}^{\omega}M &&\forall ij\in\mathcal E,\ t=t_D,\ldots,T,
\end{aligned}\tag{2e}
$$

$$
\begin{aligned}
V_{jt}-V_{it}&\geq-2(R_{ij}P_{ijt}+X_{ij}Q_{ijt})-B_{ijt}^{\omega}M &&\forall ij\in\mathcal E,\ t=t_D,\ldots,T,
\end{aligned}\tag{2f}
$$

$$
\begin{aligned}
s_{gt}^p-s_{g,t-1}^p&\geq R_g^D-B_{gt}^{\omega}M &&\forall g\in\mathcal G,\ t=t_D,\ldots,T,
\end{aligned}\tag{2g}
$$

$$
\begin{aligned}
s_{gt}^p-s_{g,t-1}^p&\leq R_g^U+B_{gt}^{\omega}M &&\forall g\in\mathcal G,\ t=t_D,\ldots,T,
\end{aligned}\tag{2h}
$$

$$
\begin{aligned}
\underline{s}_g^p(1-B_{gt}^{\omega})\leq s_{gt}^p&\leq\bar{s}_g^p(1-B_{gt}^{\omega}) &&\forall g\in\mathcal G,\ t=t_D,\ldots,T,
\end{aligned}\tag{2i}
$$

$$
\begin{aligned}
\underline{s}_g^q(1-B_{gt}^{\omega})\leq s_{gt}^q&\leq\bar{s}_g^q(1-B_{gt}^{\omega}) &&\forall g\in\mathcal G,\ t=t_D,\ldots,T,
\end{aligned}\tag{2j}
$$

$$
\begin{aligned}
\underline V_i\leq V_{it}&\leq\bar V_i &&\forall i\in\mathcal N,\ t=t_D,\ldots,T,
\end{aligned}\tag{2k}
$$

$$
\begin{aligned}
w_{bt}&=w_{b,t-1}-y_{bt}\Delta_t &&\forall b\in\mathcal B,\ t=t_D,\ldots,T,
\end{aligned}\tag{2l}
$$

$$
\begin{aligned}
(z_{bt}^p)^2+(z_{bt}^q)^2&\leq u_b^2 &&\forall b\in\mathcal B,\ t=t_D,\ldots,T,
\end{aligned}\tag{2m}
$$

$$
\begin{aligned}
z_{bt}^p&\leq\alpha_b^\ell y_{bt}+\beta_b^\ell &&\forall b\in\mathcal B,\ \ell\in\mathcal L_b,\ t=t_D,\ldots,T,
\end{aligned}\tag{2n}
$$

$$
\begin{aligned}
0\leq w_{bt}&\leq\bar I_b &&\forall b\in\mathcal B,\ t=t_D,\ldots,T,
\end{aligned}\tag{2o}
$$

$$
\begin{aligned}
0\leq u_b&\leq\bar u_b &&\forall b\in\mathcal B,
\end{aligned}\tag{2p}
$$

$$
\begin{aligned}
L_{it}^{p+},L_{it}^{p-},L_{it}^{q+},L_{it}^{q-}&\geq0 &&\forall i\in\mathcal N,\ t=t_D,\ldots,T,
\end{aligned}\tag{2q}
$$

$$
\begin{aligned}
s_{g,t_D-1}^p&=\hat s_{g,t_D-1}^p &&\forall g\in\mathcal G,
\end{aligned}\tag{2r}
$$

$$
\begin{aligned}
w_{b,t_D-1}&=\hat w_{b,t_D-1} &&\forall b\in\mathcal B,
\end{aligned}\tag{2s}
$$

$$
\begin{aligned}
u_b&=\hat u_b &&\forall b\in\mathcal B.
\end{aligned}\tag{2t}
$$

## 递推与状态约定
原文式（2a）将一个事故索引用于两个角色；这里区分当前事故的恢复期和独立的下一事故概率。全部完整历史均保留，包括零概率历史。式（1a）中 $1+t>T$ 的续期项直接为零。根节点初始电量为给定输入：

$$
w_{b0}=w_b^{\mathrm{initial}},\qquad 0\leq w_b^{\mathrm{initial}}\leq\bar I_b.
$$

每条物理边只记录一个方向。母线求和中的 $\sum_{ij\in\mathcal E}P_{ijt}$ 表示储存方向流出量减流入量，$Q$ 同理；反向弧值为其相反数。机组界、储能界和恢复期可因设备或场景而异，母线电压区间不必有公共交集。


$$
\begin{aligned}
C_{t_1,t_2}(s^p,L^{p+},L^{p-},L^{q+},L^{q-})
={}&\sum_{t=t_1}^{\min\{t_2,T\}}\left[\sum_{i\in\mathcal N}c^l\left(L_{it}^{p+}+L_{it}^{p-}+L_{it}^{q+}+L_{it}^{q-}\right)\right.\\
&\left.\hspace{31mm}+\sum_{g\in\mathcal G}\left(c_{g,2}(s_{gt}^p)^2+c_{g,1}s_{gt}^p\right)\right].
\end{aligned}\tag{C}
$$
