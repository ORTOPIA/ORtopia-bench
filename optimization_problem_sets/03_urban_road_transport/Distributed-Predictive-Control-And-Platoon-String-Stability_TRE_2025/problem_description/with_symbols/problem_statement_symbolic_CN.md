# 局部预测控制问题 $\mathscr P_i(t)$

**数据与轨迹。** 跟随车编号为 $i\in\{1,\ldots,N\}$，虚拟领航车编号为 $0$。边 $j\to i$ 表示 $i$ 接收 $j$ 的信息。增广通信图是有向无环图，包含以 $0$ 为根的有向生成树。原文紧接着写出遍历全部节点的序列 $n_0=0,\ldots,n_N=i$，并将 $i$ 重复用作遍历下标。存在这种路径比根节点可达各车的条件更强。令 $I=\mathbb I_i$ 为非空入邻居集合，$m=|I|$，$f\in I$ 为指定的最近入邻居。论文未给出通用距离度量、并列处理规则或沿边的编号次序。记 $H=N_p$，$d=\Delta t$，$C=(1,0)$，$D=(0,1)$，$A_d=\left(\begin{smallmatrix}1&d\\0&1\end{smallmatrix}\right)$，$B_d=(0,d)^\mathsf T$。原文对起点严格小于终点的情形定义闭整数区间。实例的时域长度使移位所需的缩短区间也符合该定义。

在固定时刻 $t$，将预测量 $\bar x_i^p(k\mid t),\bar u_i^p(k\mid t),\bar e_i^p(k\mid t),s_i^p(k\mid t),S_i^p(k\mid t)$ 简记为 $x_k,u_k,e_k,s_k,S_k$。上标 $a$ 表示本窗口内已固定的假设轨迹，星号表示原文更新公式中的优化解。给定当前标称状态 $\bar x_i(t)$、过去各时刻 $0\leq\tau<t$ 的记录 $\bar e_i(0\mid\tau)$、本车假设状态 $x^a_{i,k}$、接收的状态 $x^a_{j,k}$ 及滑模值 $s^a_{f,k}$。领航车满足 $s^a_{0,k}=0$。历史误差保留原文未标轨迹上标的写法。$l,h_i$ 表示固定距离和车头时距，$k_i>0$，$0<\beta<1$。标量权重 $Q_i,R_i>0$，二维状态权重 $F_i$ 正定。

**目标（14a）、（15）。** 选择 $u_0,\ldots,u_{H-1}\in\mathbb R$，使下式最小。

$$J_i=\sum_{k=0}^{H-1}\left(\sqrt{Q_i}|S_k|+\sqrt{R_i}|u_k|+\sqrt{(x_k-x^a_{i,k})^\mathsf T F_i(x_k-x^a_{i,k})}\right).$$

三项均为未平方的范数。求和止于 $H-1$，只计入跟随车 $i$ 的代价。

**约束（14b）至（14i）。** 定义间距函数 $E_i(x,\{y_j\})=m^{-1}\sum_{j\in I}[Cx-Cy_j+(i-j)(l+h_iDx)]$。记 $K=k_{xi}$，要求

$$x_0=\bar x_i(t),\qquad x_{k+1}=A_dx_k+B_du_k,\qquad u_k\in(\mathbb U_i\ominus K\mathbb Z_{xi})\ominus k_{di}\mathbb W_i\quad(0\leq k<H).$$

$$\begin{aligned}e_k&=E_i(x_k,\{x^a_{j,k}\}),\\s_k&=e_k+k_i d\left(\sum_{\tau=0}^{t-1}\bar e_i(0\mid\tau)+\sum_{r=0}^k e_r\right),\\S_k&=\beta^{i-f}s^a_{f,k}-s_k,\qquad x_k\in\mathbb X_i\ominus\mathbb Z_{xi}\quad(0\leq k\leq H),\\S_H&=0.\end{aligned}$$

两处编号差均保留符号。初始时历史和为空，预测和包含 $e_0$ 和 $e_k$。终端条件为 $s_H=\beta^{i-f}s^a_{f,H}$，一般情况下 $s_H$ 或 $e_H$ 可以非零。庞特里亚金差定义为 $A\ominus B=\{z:z+B\subseteq A\}$。实际状态集和输入集保持抽象，收紧结果可能为空。原文要求反馈增益 $K$ 稳定状态偏差，偏差管束 $\mathbb Z_{xi}$ 鲁棒正不变。对一般紧扰动区间 $\mathbb W_i$，输入收紧中的 $k_{di}$ 缺少定义。

**实际控制与通信更新。** 实际车辆满足 $\dot p_i=v_i$，$\dot v_i=u_i+d_i$，$d_i\in\mathbb W_i$。标称模型取无扰动运动。对同一时刻的实际或标称状态使用 $E_i$，分别得到（4）或（5）的间距误差。速度误差为相应的 $v_i-v_0$。连续滑模面上的关系（8）至（10）由 $s_i=\bar e_i+\int_0^t k_i\bar e_i(\tau)\,d\tau$ 和 $S_i=\beta^{i-f}s_f-s_i$ 给出 $\dot{\bar e}_i=-k_i\bar e_i$。预测问题在 $H$ 处施加滑模面等式。

算法一初始化 $\bar u_i^a(k\mid0)=0$，并按原文令 $\bar x_i^a(0\mid0)=x_i(t)$，再按欧拉方程匀速推进。原文给出 $\widehat v_i(0)=v_i(0)$，未说明后续用途，也未给出跟随车初始 $s_i^a$ 数组。各车向出邻居发送假设状态和滑模轨迹。若接收方需要某辆跟随车的初始滑模消息，就需另行提供。在本次假设轨迹终点取 $e^a_H=E_i(x^a_{i,H},\{x^a_{j,H}\})$，由（17）计算

$$u_v=\frac{\sum_{j\in I}(Dx^a_{j,H}-Dx^a_{i,H})-m k_i e^a_H}{h_i\sum_{j\in I}(i-j)}.$$

若分母为零，该延拓无定义，当前局部约束（14）仍可单独求值。虚拟输入在 $H$ 个决策输入之外构造。以 $+$ 表示下一控制时刻，对 $k<H$ 取 $x^{a,+}_{i,k}=x^*_{k+1}$、$s^{a,+}_{i,k}=s^*_{k+1}$。对 $k<H-1$ 移入 $u^*_{k+1}$，在 $H-1$ 处补入 $u_v$，并令 $s^{a,+}_{i,H}=0$。展示公式（16）给出 $x^{a,+}_{i,H}=A_dx^a_{i,H}+B_du_v$。算法一的另一写法为 $A_dx^{a,+}_{i,H-1}+B_d\bar u_i^*(H-1\mid t+1)$。冻结版本采用公式（16）。下一标称状态为 $\bar x_i(t+1)=A_d\bar x_i(t)+B_du^*_0$，施加的实际输入由（12）给出，即 $u_{\rm act}=u^*_0+K(x_i(t)-\bar x_i(t))$。

**有限实例。** 一辆跟随车接收匀速领航车的轨迹。扰动集合只有零，输入约束中与之对应的像也只有零。实际系统在相邻采样间保持加速度，名义位置按欧拉法更新。每次执行一步，均对当前时域报告 \(L_t\leq\min J_i(t)\leq U_t\) 及相对间隙 \((U_t-L_t)/(1+|U_t|)\)。
