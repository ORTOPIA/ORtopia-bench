# 混合车队的单时域区间预测控制

按论文式 (50) 联合求解整段控制序列和状态序列。先用题给的升维函数、离线矩阵集合及误差界传播可达区间，再验证控制和状态满足原题约束，并给出目标值与可核验的界。

## 物理量、输入与决策变量

在时刻 $k$，车辆 0 是车队外的先导车，车辆 1 是受控的网联自动驾驶车，车辆 $2,\ldots,n$ 由人工驾驶。记 $d=2n$、$m=n_z>d$、$\bar x=x(k)$。物理状态按车辆顺序排列，每辆车贡献间距和车速 $(s_j,v_j)$，其中 $s_j=p_{j-1}-p_j$。标量控制量是车辆 1 的加速度。扰动测量值为 $\bar\epsilon=v_0(k)$，标量 $\vartheta$ 表示作用于指令的加性非时延攻击，$\omega\in\mathbb R^d$ 是无法直接观测的物理噪声。式 (13) 假设 $|\epsilon|\le e$、$|\vartheta|\le h$、$|\omega|\le\omega_{\max}$，其中 $e=\epsilon_{\max}$、$h=\vartheta_{\max}$，向量不等式逐坐标成立。

联合选择 $u_i=u(i\mid k)\in\mathbb R$，$i=0,\ldots,N-1$，以及 $x_j=x(j\mid k)\in\mathbb R^d$，$j=1,\ldots,N$。各步共用时刻 $k$ 的参考向量 $r=(s_1^*,v_1^*,\ldots,s_n^*,v_n^*)^\top$。设共用的间距和速度偏差限值为 $D_s,D_v$，指令幅值上限为 $U_m$，则

$$D_x=\mathbf1_n\otimes(D_s,D_v)^\top,\quad X_l=r-D_x,\quad X_u=r+D_x,\quad \mathcal X=[X_l,X_u],\quad \mathcal U=[-U_m,U_m].$$

取 $Q_x=\operatorname{diag}(\rho_s,\rho_v)$、$Q=\operatorname{blkdiag}_{j=1}^n(\xi^{j-1}Q_x)$，其中 $0<\xi\le1$。原文将 $R,\rho_s,\rho_v$ 定义为标量权重，对一般情形未另列符号限制。

## 离线确定的模型集合

向量带状多面体记为 $\langle c,G\rangle=\{c+G\beta:\|\beta\|_\infty\le1\}$。矩阵带状多面体的元素为 $C+\sum_a\beta_aG_a$，每个生成矩阵对应一个独立取遍 $[-1,1]$ 的系数。离线采集采用具有持续激励性的控制、扰动和攻击序列 $U,E,F$，每个序列有 $T+1$ 个样本。实测状态矩阵 $X$ 的尺寸为 $d\times(T+1)$。固定提升映射 $\phi(x)=[x;g(x)]$ 保留全部物理坐标。编码器各层先作仿射变换，隐藏层使用 ReLU，输出层直接给出仿射结果。逐列提升 $X$ 得到 $Z$。下标减号表示取第 $1$ 至 $T$ 列，加号表示取第 $2$ 至 $T+1$ 列。除采集信号的持续激励条件外，还要求 $D=\operatorname{col}(Z_-,U_-,E_-,F_-)$ 的秩为 $m+3$，$Z_+$ 的秩为 $m$。这里 $\operatorname{col}$ 表示按所列顺序纵向堆叠。

令 $s=\sigma_{\max}\in\mathbb R^m$、$v=\varrho_{\max}\in\mathbb R^d$，相应的加性误差集合为 $S=\langle0,\operatorname{diag}s\rangle$ 和 $V_e=\langle0,\operatorname{diag}v\rangle$。误差历史的矩阵带状多面体 $\mathcal M_\sigma,\mathcal M_\varrho$ 均以零矩阵为中心。每个输出坐标 $j$ 和转移时刻 $t$ 对应一个生成矩阵，仅在位置 $(j,t)$ 放置 $s_j$ 或 $v_j$，其余元素均为零。式 (39)–(40) 给出

$$\mathcal K=(Z_+-\mathcal M_\sigma)D^\dagger\subset\mathbb R^{m\times(m+3)},\qquad \mathcal C=(X_+-\mathcal M_\varrho)Z_+^\dagger\subset\mathbb R^{d\times m}.$$

上标 $\dagger$ 表示 Moore–Penrose 伪逆。这两个集合包络与数据相容的矩阵，对应模型为 $z^+=[A\ B\ H\ J][z;u;\epsilon;\vartheta]+\sigma$、$x^+=Cz^++\varrho$。在线优化期间，离线量均已固定。式 (45) 指定 $U_i=\langle u_i,0\rangle=\{u_i\}$、$E_k=\langle\bar\epsilon,e\rangle=[\bar\epsilon-e,\bar\epsilon+e]$、$F_a=\langle0,h\rangle=[-h,h]$。扰动预测区间以实测值为中心，式 (13) 的绝对值约束以零为中心。

## 原文的区间问题

记 $L_i=\hat{\mathcal R}^z(i\mid k)$、$Y_i=\hat{\mathcal R}(i\mid k)$。下式中的 (50b)–(50f) 对**每个** $i=0,\ldots,N-1$ 成立，(50g)–(50h) 各施加一次。$\oplus$ 表示闵可夫斯基和。

$$\begin{aligned}
\min_{(u_i)_{i=0}^{N-1},\,(x_j)_{j=1}^N}\quad &\sum_{i=0}^{N-1}\big[(x_{i+1}-r)^\top Q(x_{i+1}-r)+R u_i^2\big] &&(50\mathrm a)\\
L_{i+1}&=\mathcal K(L_i\times U_i\times E_k\times F_a)\oplus S &&(50\mathrm b)\\
Y_{i+1}&=\mathcal C L_{i+1}\oplus V_e &&(50\mathrm c)\\
\ell_{i+1}&\ge X_l,\qquad b_{i+1}\le X_u &&(50\mathrm d)\\
x_{i+1}&\ge\ell_{i+1},\qquad x_{i+1}\le b_{i+1} &&(50\mathrm e)\\
u_i&\in\mathcal U &&(50\mathrm f)\\
x_0&=\bar x &&(50\mathrm g)\\
Y_0&=\langle\bar x,0\rangle &&(50\mathrm h).
\end{aligned}$$

在 (50c) 与 (50d) 之间，按式 (49) 取 $[\ell_j,b_j]=\operatorname{interval}(Y_j)$。若物理集合表示为 $Y_j=\langle c_j,G_j\rangle$，由式 (5) 逐坐标计算 $\ell_j=c_j-\sum_a|G_j[:,a]|$、$b_j=c_j+\sum_a|G_j[:,a]|$。固定候选指令后，集合乘积遍历矩阵和自变量的所有允许组合，集合加法遍历所有允许的加性误差。整个区间盒必须满足 (50d)，优化器在盒内选择物理状态用于 (50e) 和 (50a)。下一步预测使用 $L_{i+1}$。式 (50) 替换了式 (48) 中相应的集合约束，没有附加标称轨迹等式或终端约束。

原文显式初始化的集合只有 $Y_0$。对给定输入，将固定提升映射作用于测量单点即可推得 $L_0=\{\phi(\bar x)\}$。投影误差从第一个预测步开始计入。对于一般的不确定矩阵乘积，现有材料未给出具体的普通带状多面体包络方法及生成元降阶规则。

## 十个合成输入的精确构造

小、中、大实例的 $(d,N)$ 分别为 $(34,3)$、$(6,2)$、$(6,3)$。各档均取 $m=d+1$、$\phi(x)=[x;|x_1|]$，其中 $x_1$ 是第一个物理坐标。取 $\bar\epsilon=0$、$s=(\mathbf1_d^\top,\lambda)^\top$、$\lambda\in\{5,6\}$、$v=\mathbf1_d$。定义 $f(z)=\max(|z_1|,|z_m|)+\sum_{j=2}^d|z_j|$、$M_0=f(\phi(\bar x))$、$\kappa=2/3$。每步计算

$$a=1+M_i+|u_i|+e+h,\qquad M_{i+1}=(\lambda+d-1)a,\qquad B_{i+1}=(\lambda+d)a+1.$$

**加入提升误差前**，预测矩阵乘积的中心为 $\kappa u_i e_1^{(m)}$，半宽向量为 $s(a-1)$，其中 $e_1^{(p)}$ 是 $p$ 维空间的第一坐标向量。加入 $S$ 后，所得提升集合 $L_{i+1}$ 的半宽为 $sa$。对这个新的提升集合进行投影，**加入投影误差前**的矩阵乘积以 $c=\kappa u_i e_1^{(d)}$ 为中心，各坐标半宽均为 $(\lambda+d)a$。加入 $V_e$ 后，物理集合 $Y_{i+1}$ 的两端为 $\ell_{i+1}=c-B_{i+1}\mathbf1_d$、$b_{i+1}=c+B_{i+1}\mathbf1_d$。固定指令时，各点的预测像同心且相互嵌套，最大的盒可以达到。投影时，提升盒的每一个物理顶点都可与 $z_m=\lambda a$ 同时取到，使 $f(z)=M_{i+1}$。各输出行可独立取值，围绕全部 $2^d$ 个顶点的区间盒相互衔接，覆盖整个扩大的盒。

这些合成输入的权重为正，各步的有符号加速度范围为负三至正三，仅第一项车间距的参考值非零。在每个预测步施加包含约束和有符号的加速度约束。提交有符号控制序列、各步选定的状态、原目标总成本、全局下界和首个控制量。在线控制器执行首个控制后重新测量状态。每个给定实例覆盖一个规划时域。

来源为 Li 等人的 *Robust Nonlinear Data-Driven Predictive Control for Mixed Vehicle Platoons via Koopman Operator and Reachability Analysis*，arXiv:2502.16466v2，PDF 物理第 4 至 6、8、10 至 18 页。
