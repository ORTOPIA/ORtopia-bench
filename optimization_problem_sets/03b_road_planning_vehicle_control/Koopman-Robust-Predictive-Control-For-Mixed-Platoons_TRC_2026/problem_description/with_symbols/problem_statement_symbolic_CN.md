# 混合车队的滚动预测控制

在时刻 $k$，车辆 0 是车队外的先导车，车辆 1 是受控的网联自动驾驶车，车辆 $2,\ldots,n$ 由人工驾驶。记 $d=2n$、$m=n_z>d$、$\bar x=x(k)$。物理状态按车辆顺序排列，每辆车贡献间距和车速 $(s_j,v_j)$，其中 $s_j=p_{j-1}-p_j$。标量控制量是车辆 1 的加速度。扰动测量值为 $\bar\epsilon=v_0(k)$，标量 $\vartheta$ 表示作用于指令的加性非时延攻击，$\omega\in\mathbb R^d$ 是无法直接观测的物理噪声。假设 $|\epsilon|\le e$、$|\vartheta|\le h$、$|\omega|\le\omega_{\max}$，其中 $e=\epsilon_{\max}$、$h=\vartheta_{\max}$，向量不等式逐坐标成立。

设最后一个控制时刻为 $N_s$。在每个 $k=0,\ldots,N_s$，车辆 1 只执行当前最优指令序列中的第一条指令 $u^*(0\mid k)$。下一控制时刻以新测得的状态为起点重新规划。在时刻 $k$ 的 $N$ 步预测时域内，联合选择 $u_i=u(i\mid k)\in\mathbb R$，$i=0,\ldots,N-1$，以及 $x_j=x(j\mid k)\in\mathbb R^d$，$j=1,\ldots,N$。各步共用时刻 $k$ 的参考向量 $r=(s_1^*,v_1^*,\ldots,s_n^*,v_n^*)^\top$。设共用的间距和速度偏差限值为 $D_s,D_v$，指令幅值上限为 $U_m$，则

$$D_x=\mathbf1_n\otimes(D_s,D_v)^\top,\quad X_l=r-D_x,\quad X_u=r+D_x,\quad \mathcal X=[X_l,X_u],\quad \mathcal U=[-U_m,U_m].$$

取 $Q_x=\operatorname{diag}(\rho_s,\rho_v)$、$Q=\operatorname{blkdiag}_{j=1}^n(\xi^{j-1}Q_x)$，其中 $0<\xi\le1$。$R,\rho_s,\rho_v$ 为标量权重。

向量带状多面体记为 $\langle c,G\rangle=\{c+G\beta:\|\beta\|_\infty\le1\}$。矩阵带状多面体的元素为 $C+\sum_a\beta_aG_a$，每个生成矩阵对应一个独立取遍 $[-1,1]$ 的系数。离线采集采用具有持续激励性的控制、扰动和攻击序列 $U,E,F$，每个序列有 $T+1$ 个样本。实测状态矩阵 $X$ 的尺寸为 $d\times(T+1)$。固定提升映射 $\phi(x)=[x;g(x)]$ 保留全部物理坐标。编码器各层先作仿射变换，隐藏层使用 ReLU，输出层直接给出仿射结果。逐列提升 $X$ 得到 $Z$。下标减号表示取第 $1$ 至 $T$ 列，加号表示取第 $2$ 至 $T+1$ 列。除采集信号的持续激励条件外，还要求 $D=\operatorname{col}(Z_-,U_-,E_-,F_-)$ 的秩为 $m+3$，$Z_+$ 的秩为 $m$。这里 $\operatorname{col}$ 表示按所列顺序纵向堆叠。

令 $s=\sigma_{\max}\in\mathbb R^m$、$v=\varrho_{\max}\in\mathbb R^d$，相应的加性误差集合为 $S=\langle0,\operatorname{diag}s\rangle$ 和 $V_e=\langle0,\operatorname{diag}v\rangle$。误差历史的矩阵带状多面体 $\mathcal M_\sigma,\mathcal M_\varrho$ 均以零矩阵为中心。每个输出坐标 $j$ 和转移时刻 $t$ 对应一个生成矩阵，仅在位置 $(j,t)$ 放置 $s_j$ 或 $v_j$，其余元素均为零。预测和投影矩阵集合分别为

$$\mathcal K=(Z_+-\mathcal M_\sigma)D^\dagger\subset\mathbb R^{m\times(m+3)},\qquad \mathcal C=(X_+-\mathcal M_\varrho)Z_+^\dagger\subset\mathbb R^{d\times m}.$$

上标 $\dagger$ 表示 Moore–Penrose 伪逆。这两个集合包络与数据相容的矩阵，对应模型为 $z^+=[A\ B\ H\ J][z;u;\epsilon;\vartheta]+\sigma$、$x^+=Cz^++\varrho$。在线优化期间，离线量均已固定。令 $U_i=\langle u_i,0\rangle=\{u_i\}$、$E_k=\langle\bar\epsilon,e\rangle=[\bar\epsilon-e,\bar\epsilon+e]$、$F_a=\langle0,h\rangle=[-h,h]$。扰动预测区间以实测值为中心，绝对值约束以零为中心。

记 $L_i$ 和 $Y_i$ 分别为提升可达集和物理可达集，$L_0=\{\phi(\bar x)\}$，$\oplus$ 表示闵可夫斯基和。下列逐步约束对每个 $i=0,\ldots,N-1$ 成立。

$$\begin{aligned}
\min_{(u_i)_{i=0}^{N-1},\,(x_j)_{j=1}^N}\quad &\sum_{i=0}^{N-1}\big[(x_{i+1}-r)^\top Q(x_{i+1}-r)+R u_i^2\big]\\
L_{i+1}&=\mathcal K(L_i\times U_i\times E_k\times F_a)\oplus S\\
Y_{i+1}&=\mathcal C L_{i+1}\oplus V_e\\
\ell_{i+1}&\ge X_l,\qquad b_{i+1}\le X_u\\
x_{i+1}&\ge\ell_{i+1},\qquad x_{i+1}\le b_{i+1}\\
u_i&\in\mathcal U\\
x_0&=\bar x\\
Y_0&=\langle\bar x,0\rangle.
\end{aligned}$$

$[\ell_j,b_j]$ 是 $Y_j$ 的逐坐标区间包络。当 $Y_j=\langle c_j,G_j\rangle$ 时，$\ell_j=c_j-\sum_a|G_j[:,a]|$，$b_j=c_j+\sum_a|G_j[:,a]|$。集合乘积遍历矩阵和自变量的所有允许组合，集合加法遍历所有允许的加性误差。
