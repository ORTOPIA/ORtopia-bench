# 单次 MPC 更新的选定松弛半定规划

**索引与输入。** 令 $T=k+PH(k)$，$J=\{k,\ldots,T\}$，$J_r=\{t\in J:t_{r,a}(k)\le t\le t_{r,b}(k)\}$。观测状态、预测时域、步长 $\Delta t$、安全时距 $\tau=\tau^{\min}$、拥堵停车间距 $s^{jam}$、红灯起止时刻、加速度上下界及限速均为输入。记 $z=(l_0,v_0,l_c,v_c)^\top$。前两个分量描述紧邻前车，参考状态选择矩阵提取后两个分量，保留原表中的下标 $c$。

式 (47) 的联合分布模糊集由满足以下条件的概率律组成：$\Pr(z\in S)=1$，$(\mathbb Ez-\mu)^\top\Sigma^{-1}(\mathbb Ez-\mu)\le\gamma_3$，且 $\mathbb E[(z-\mu)(z-\mu)^\top]\preceq\gamma_4\Sigma$。原文取闭凸集 $S$，并要求 $\gamma_3\ge0$、$\gamma_4\ge1$。冻结输入使用 $S=\mathbb R^4$，每次更新提供一组静态联合样本。对样本点 $a_i$ 和权重 $w_i$，取 $\pi_i=w_i/\sum_h w_h$、$m=\sum_i\pi_i a_i$、$V=\sum_i\pi_i(a_i-m)(a_i-m)^\top$。用联合样本计算 $(\mu,\Sigma)$，逐阶段分别用原始前车样本和安全时距前车样本计算 $(m_t,V_{1t})$、$(m_t,V_{2t})$。两组阶段样本的均值相同。安全置信度满足 $0<\gamma_1,\gamma_2<1$。

**式 (69) 的修正。** 取 $E=[I_2\;0]$、$F=[0\;I_2]$、$Q_p=\left[\begin{smallmatrix}1&\tau\\0&1\end{smallmatrix}\right]$、$C=E^\top Q_p+F^\top=\left[\begin{smallmatrix}Q_p\\I_2\end{smallmatrix}\right]$、$L=Q_p^\top Q_p+I_2$、$R=I_1$。展开 $\|Ez-Q_px\|^2+\|Fz-x\|^2$ 得 $z^\top I_4z-2z^\top Cx+x^\top Lx$。原文式 (66)、(69) 将 $4\times4$ 的 Gram 系数乘以二维状态，维数不相容。展开式确定了 $4\times2$ 的交叉项系数，因此上图块的右上列含 $+Cx$。式 (23) 的参考跟踪截至 $T-1$。依据式 (40) 以及式 (68)–(69) 的矩阵块，选定模型将两个残差都保留到 $T$。

**决策变量与目标 (68)。** 状态 $x_t=(l_t,v_t)^\top\in\mathbb R^2$ 定义到 $T+1$。每个 $t\in J$ 均有 $u_t,r_t,s_{d,t}\in\mathbb R$，$p_t,q_t\in\mathbb R^4$，$Q_t,P_t\in\mathbb S^4$，$X_t\in\mathbb S^2$，$U_t\in\mathbb S^1$，其中 $\mathbb S^h$ 为实对称矩阵空间。$Q,P,p,q,r$ 分别简记原文带下标 $d$ 的对应变量。令 $D\bullet H=\operatorname{tr}(D^\top H)$，最小化

$$\sum_{t\in J}\big[(\gamma_4\Sigma-\mu\mu^\top)\bullet Q_t+r_t+\Sigma\bullet P_t-2\mu^\top p_t+\gamma_3s_{d,t}\big].$$

**矩约束与上图约束 (69)–(70)。** 对每个 $t\in J$，施加 $q_t=-p_t-Q_t\mu$，令 $b_t=q_t/2+Cx_t$，并要求

$$\begin{bmatrix}Q_t-I_4&b_t\\ b_t^\top&r_t-L\bullet X_t-R\bullet U_t\end{bmatrix}\succeq0,\qquad \begin{bmatrix}P_t&p_t\\p_t^\top&s_{d,t}\end{bmatrix}\succeq0,\qquad Q_t\succeq0,\quad r_t\ge0,\quad X_t\succeq0,\quad U_t\succeq0.$$

第一个矩阵块中印作 $r_d$ 的量取本阶段的上图变量 $r_t$。目标保留式 (68) 的负均值项和系数，这与式 (65) 的写法有差异。右上列保留式 (69) 的二分之一系数，这与式 (64) 的写法有差异。最终松弛仅要求两个提升变量 $X_t,U_t$ 各自半正定，没有秩条件，也没有将它们与 $x_t,u_t$ 相连的等式或舒尔块约束。

**安全约束 (71)–(72)。** 令 $m_{l,t}=(m_t)_1$，$h_{it}=\sqrt{\gamma_i(V_{it})_{11}/(1-\gamma_i)}$。两个标量约束为

$$l_t+h_{1t}\le m_{l,t}-s^{jam}\quad(t\in J_r),\qquad l_t+\tau v_t+h_{2t}\le m_{l,t}-s^{jam}\quad(t\in J).$$

对应的行向量为 $K_r=(1,0)$、$K_s=(1,\tau)$、$G_r=G_s=(-1,0)$。推导这两行时引用的单侧切比雪夫定理以给定均值和协方差为前提。对更大的矩不确定集合也成立的等价性，原文未给出充分条件。

**车辆约束 (73)–(78)。** 取 $A=\left[\begin{smallmatrix}1&\Delta t\\0&1\end{smallmatrix}\right]$、$B=((\Delta t)^2/2,\Delta t)^\top$，施加 $x_k=x^{obs}(k)$；对所有 $t\in J$ 施加 $x_{t+1}=Ax_t+Bu_t$。每个阶段的式 (75)、(77) 各施加一次 $u^{\min}\le u_t\le u^{\max}$，式 (76)、(78) 各施加一次 $v_t\le v^{limit}$。车速只有上界。最后一条动力学约束产生 $x_{T+1}$，目标及阶段不等式均截至 $T$。

本模型是对 Zhao 与 Zhang 发表于 *Transportation Research Part B* 145 (2021) 第 4.2.4 节、印刷页 103 所列公式的明确重构，DOI 为 10.1016/j.trb.2020.12.009。所给证书覆盖该重构模型的十次冻结单步更新。
