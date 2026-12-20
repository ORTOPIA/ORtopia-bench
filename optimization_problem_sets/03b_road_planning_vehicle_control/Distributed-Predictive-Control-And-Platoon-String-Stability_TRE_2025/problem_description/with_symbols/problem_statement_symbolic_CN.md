# 局部预测控制问题 $\mathscr P_i(t)$

**数据与轨迹。** 跟随车编号为 $i\in\{1,\ldots,N\}$，虚拟领航车编号为 $0$。边 $j\to i$ 表示 $i$ 接收 $j$ 的信息。增广通信图是有向无环图，包含以 $0$ 为根的有向生成树。令 $I=\mathbb I_i$ 为非空入邻居集合，$m=|I|$，$f\in I$ 为指定的最近入邻居。记 $H=N_p$，$d=\Delta t$，$C=(1,0)$，$D=(0,1)$，$A_d=\left(\begin{smallmatrix}1&d\\0&1\end{smallmatrix}\right)$，$B_d=(0,d)^\mathsf T$。

在固定时刻 $t$，将预测量 $\bar x_i^p(k\mid t),\bar u_i^p(k\mid t),\bar e_i^p(k\mid t),s_i^p(k\mid t),S_i^p(k\mid t)$ 简记为 $x_k,u_k,e_k,s_k,S_k$。上标 $a$ 表示本窗口内已固定的假设轨迹，星号表示优化解。给定当前标称状态 $\bar x_i(t)$、过去各时刻 $0\leq\tau<t$ 的记录 $\bar e_i(0\mid\tau)$、本车假设状态 $x^a_{i,k}$、接收的状态 $x^a_{j,k}$ 及滑模值 $s^a_{f,k}$。领航车满足 $s^a_{0,k}=0$。$l,h_i$ 表示固定距离和车头时距，$k_i>0$，$0<\beta<1$。标量权重 $Q_i,R_i>0$，二维状态权重 $F_i$ 正定。

选择 $u_0,\ldots,u_{H-1}\in\mathbb R$，使下式最小。

$$J_i=\sum_{k=0}^{H-1}\left(\sqrt{Q_i}|S_k|+\sqrt{R_i}|u_k|+\sqrt{(x_k-x^a_{i,k})^\mathsf T F_i(x_k-x^a_{i,k})}\right).$$

定义间距函数 $E_i(x,\{y_j\})=m^{-1}\sum_{j\in I}[Cx-Cy_j+(i-j)(l+h_iDx)]$。记 $K=k_{xi}$，要求

$$x_0=\bar x_i(t),\qquad x_{k+1}=A_dx_k+B_du_k,\qquad u_k\in(\mathbb U_i\ominus K\mathbb Z_{xi})\ominus k_{di}\mathbb W_i\quad(0\leq k<H).$$

$$\begin{aligned}e_k&=E_i(x_k,\{x^a_{j,k}\}),\\s_k&=e_k+k_i d\left(\sum_{\tau=0}^{t-1}\bar e_i(0\mid\tau)+\sum_{r=0}^k e_r\right),\\S_k&=\beta^{i-f}s^a_{f,k}-s_k,\qquad x_k\in\mathbb X_i\ominus\mathbb Z_{xi}\quad(0\leq k\leq H),\\S_H&=0.\end{aligned}$$

两处编号差均保留符号。$A\ominus B=\{z:z+B\subseteq A\}$。$\mathbb X_i,\mathbb U_i$ 是允许的状态集和输入集，$K$ 使状态偏差稳定，$\mathbb Z_{xi}$ 为鲁棒正不变偏差管束，$k_{di}$ 为扰动系数。

**实际控制与通信更新。** 实际车辆满足 $\dot p_i=v_i$，$\dot v_i=u_i+d_i$，$d_i\in\mathbb W_i$。标称模型取无扰动运动。初始假设轨迹以实际状态为起点，按零加速度匀速推进。各车向出邻居发送假设状态和滑模轨迹。若接收方需要某辆跟随车的初始滑模消息，就需另行提供。在本次假设轨迹终点取 $e^a_H=E_i(x^a_{i,H},\{x^a_{j,H}\})$，计算

$$u_v=\frac{\sum_{j\in I}(Dx^a_{j,H}-Dx^a_{i,H})-m k_i e^a_H}{h_i\sum_{j\in I}(i-j)}.$$

分母非零时，用 $u_v$ 延拓假设轨迹。以 $+$ 表示下一控制时刻，对 $k<H$ 取 $x^{a,+}_{i,k}=x^*_{k+1}$、$s^{a,+}_{i,k}=s^*_{k+1}$。对 $k<H-1$ 取 $u^{a,+}_{i,k}=u^*_{k+1}$，令 $u^{a,+}_{i,H-1}=u_v$，$s^{a,+}_{i,H}=0$，$x^{a,+}_{i,H}=A_dx^a_{i,H}+B_du_v$。下一标称状态为 $\bar x_i(t+1)=A_d\bar x_i(t)+B_du^*_0$，实际输入为 $u_{\rm act}=u^*_0+K(x_i(t)-\bar x_i(t))$。
