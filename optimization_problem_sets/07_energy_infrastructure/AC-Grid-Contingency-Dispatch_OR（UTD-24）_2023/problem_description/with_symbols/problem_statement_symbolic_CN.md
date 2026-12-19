# 预防型安全约束交流最优潮流：符号问题描述

采用公开说明的修订模型 B：补全事故平均求和、定义端电压、恢复式(7)、将有功自电压项平方、修正停运设备范围，并明确频率下降量的含义。这些是公开记录的修订，不声称原论文已经印成此形式。

$\mathcal N,\mathcal G,\mathcal E$ 分别是母线、发电机和交流线路集合。事故集合 $\mathcal K$ 有限且非空、不含正常状态 $0$；$\mathcal K_0=\{0\}\cup\mathcal K$。在线设备子集满足 $\mathcal G(0)=\mathcal G$、$\mathcal E(0)=\mathcal E$。固定映射 $n(g),o(e),d(e)$ 指定机组连接母线和线路两端，$n^{\rm ref}\in\mathcal N$ 为参考母线。本模型不含变压器、移相器和直流线路。

决策包括实数电压幅值和相角、机组/线路有功与无功、连续并联电纳、控制器偏差和松弛量。$\sigma^P,\sigma^Q$ 是带符号平衡残差；线路两端各自的过载松弛和互补辅助量非负。同一母线的在线机组共享 $\nu^\pm_{n(g),k}$。$\delta_k$ 表示正常频率减事故后频率，正值表示频率下降。不增加有限角差/频率范围、跨状态电纳相等或离散档位。

固定电压包络、下垂参数和额定值满足
$$
\underline V_n^E\le\underline V_n\le\overline V_n\le\overline V_n^E,\qquad A_g\ge0,\qquad 0<R_e\le R_e^E.
$$
终端电压定义为对应端点母线电压，不是新增独立变量：
$$
v_{e,o,k}:=v_{o(e),k},\qquad v_{e,d,k}:=v_{d(e),k}.
$$
$P_n^L,Q_n^L$ 为固定有功/无功负荷。$C_g$ 为给定发电费用函数，$C_e$ 在非负过载域凸且递增，$C_n^P,C_n^Q$ 凸、非线性、关于零对称。费用函数为给定输入，具体数据中的合成多项式不限定一般模型的函数形式。

最小化：

$$
\sum_{g\in\mathcal G}C_g(p_{g,0})+\sum_{e\in\mathcal E}\bigl(C_e(\sigma_{e,o,0})+C_e(\sigma_{e,d,0})\bigr)+\sum_{n\in\mathcal N}\bigl(C_n^P(\sigma_{n,0}^P)+C_n^Q(\sigma_{n,0}^Q)\bigr)+\frac{1}{|\mathcal K|}\sum_{k\in\mathcal K}\left(\sum_{e\in\mathcal E(k)}\bigl(C_e(\sigma_{e,o,k})+C_e(\sigma_{e,d,k})\bigr)+\sum_{n\in\mathcal N}\bigl(C_n^P(\sigma_{n,k}^P)+C_n^Q(\sigma_{n,k}^Q)\bigr)\right)
$$

以下全部条件均为运行约束，按所列索引覆盖正常状态和所有事故状态。

**正常/紧急电压边界（4）—（5）**

$$
\underline V_n\leq v_{n,0}\leq\overline V_n;\quad\underline V_n^E\leq v_{n,k}\leq\overline V_n^E
$$

适用范围为 $n\in\mathcal N$；第二组边界适用于全部 $k\in\mathcal K$。

**在线发电机出力边界（6）**

$$
\underline P_g\leq p_{g,k}\leq\overline P_g,\quad\underline Q_g\leq q_{g,k}\leq\overline Q_g
$$

适用范围：$g\in\mathcal G(k),k\in\mathcal K_0$。

**电压控制器连接式（7）**

$$
\nu_{n(g),k}^{+}-\nu_{n(g),k}^{-}=v_{n(g),k}-v_{n(g),0}
$$

适用范围：$g\in\mathcal G(k),k\in\mathcal K$。电压辅助量与实际母线电压变化连接，不再遗漏此式。

**无功上界互补（8）**

$$
0\leq\nu_{n(g),k}^{-}\perp\overline Q_g-q_{g,k}\geq0
$$

适用范围：$g\in\mathcal G(k),k\in\mathcal K$。

**无功下界互补（9）**

$$
0\leq\nu_{n(g),k}^{+}\perp q_{g,k}-\underline Q_g\geq0
$$

适用范围：$g\in\mathcal G(k),k\in\mathcal K$。

**有功频率下降响应（10）**

$$
\rho_{g,k}^{+}-\rho_{g,k}^{-}=p_{g,k}-(p_{g,0}+A_g\delta_k)
$$

适用范围：$g\in\mathcal G(k),k\in\mathcal K$。保留加号；delta为频率下降量。

**有功上界互补（11）**

$$
0\leq\rho_{g,k}^{-}\perp\overline P_g-p_{g,k}\geq0
$$

适用范围：$g\in\mathcal G(k),k\in\mathcal K$。

**有功下界互补（12）**

$$
0\leq\rho_{g,k}^{+}\perp p_{g,k}-\underline P_g\geq0
$$

适用范围：$g\in\mathcal G(k),k\in\mathcal K$。

**停运发电机归零（13）**

$$
p_{g,k}=q_{g,k}=0
$$

适用范围：$g\in\mathcal G\setminus\mathcal G(k),k\in\mathcal K$。停运机组不同时施加在线出力范围。

**并联电纳边界（14）**

$$
\underline B_n\leq b_{n,k}\leq\overline B_n
$$

适用范围：$n\in\mathcal N,k\in\mathcal K_0$。

**在线线路极坐标潮流（15）—（18）**

$$
p_{e,o,k}=G_ev_{o(e),k}^{2}-G_e\cos(\theta_{o(e),k}-\theta_{d(e),k})v_{o(e),k}v_{d(e),k}-B_e\sin(\theta_{o(e),k}-\theta_{d(e),k})v_{o(e),k}v_{d(e),k}
$$

$$
q_{e,o,k}=-(B_e+B_e^{CH}/2)v_{o(e),k}^{2}+B_e\cos(\theta_{o(e),k}-\theta_{d(e),k})v_{o(e),k}v_{d(e),k}-G_e\sin(\theta_{o(e),k}-\theta_{d(e),k})v_{o(e),k}v_{d(e),k}
$$

$$
p_{e,d,k}=G_ev_{d(e),k}^{2}-G_e\cos(\theta_{d(e),k}-\theta_{o(e),k})v_{d(e),k}v_{o(e),k}-B_e\sin(\theta_{d(e),k}-\theta_{o(e),k})v_{d(e),k}v_{o(e),k}
$$

$$
q_{e,d,k}=-(B_e+B_e^{CH}/2)v_{d(e),k}^{2}+B_e\cos(\theta_{d(e),k}-\theta_{o(e),k})v_{d(e),k}v_{o(e),k}-G_e\sin(\theta_{d(e),k}-\theta_{o(e),k})v_{d(e),k}v_{o(e),k}
$$

适用范围：$e\in\mathcal E(k),k\in\mathcal K_0$。有功自项是电压平方；四个潮流式仅作用于在线线路。

**停运线路潮流归零（19）**

$$
p_{e,o,k}=p_{e,d,k}=q_{e,o,k}=q_{e,d,k}=0
$$

适用范围：$e\in\mathcal E\setminus\mathcal E(k),k\in\mathcal K$。停运线路不再施加在线潮流方程。

**正常线路端电流限额（20）**

$$
\sqrt{p_{e,o,0}^{2}+q_{e,o,0}^{2}}\leq R_ev_{e,o,0}+\sigma_{e,o,0};\quad\sqrt{p_{e,d,0}^{2}+q_{e,d,0}^{2}}\leq R_ev_{e,d,0}+\sigma_{e,d,0}
$$

适用范围：$e\in\mathcal E$。两端松弛分开计费且非负；端电压使用上述明确定义。

**事故线路端电流限额（21）**

$$
\sqrt{p_{e,o,k}^{2}+q_{e,o,k}^{2}}\leq R_e^Ev_{e,o,k}+\sigma_{e,o,k};\quad\sqrt{p_{e,d,k}^{2}+q_{e,d,k}^{2}}\leq R_e^Ev_{e,d,k}+\sigma_{e,d,k}
$$

适用范围：$e\in\mathcal E(k),k\in\mathcal K$。紧急限额不低于正常限额；只约束该事故仍在线的线路。

**过载松弛变量域**

$$
\sigma_{e,o,k}\geq0,\quad\sigma_{e,d,k}\geq0
$$

适用范围：$e\in\mathcal E,k=0; e\in\mathcal E(k),k\in\mathcal K$。

**母线有功平衡（22）**

$$
\sum_{g\in\mathcal G(k):n(g)=n}p_{g,k}-P_n^L-\sum_{e\in\mathcal E(k):o(e)=n}p_{e,o,k}-\sum_{e\in\mathcal E(k):d(e)=n}p_{e,d,k}=\sigma_{n,k}^P
$$

适用范围：$n\in\mathcal N,k\in\mathcal K_0$。只累加在线设备；右端有功残差可正可负。

**母线无功平衡（23）**

$$
\sum_{g\in\mathcal G(k):n(g)=n}q_{g,k}-Q_n^L+b_{n,k}v_{n,k}^{2}-\sum_{e\in\mathcal E(k):o(e)=n}q_{e,o,k}-\sum_{e\in\mathcal E(k):d(e)=n}q_{e,d,k}=\sigma_{n,k}^Q
$$

适用范围：$n\in\mathcal N,k\in\mathcal K_0$。右端无功残差带符号，并联电纳项为正号。

**参考母线角**

$$
\theta_{n^{\mathrm{ref}},k}=0
$$

适用范围：$k\in\mathcal K_0$。
