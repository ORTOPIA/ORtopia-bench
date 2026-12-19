# 双端反射工作量的平稳需求控制

## 生产经营问题

产品 $i=1,\ldots,I$ 由货品与预先承诺的交期 $d_i\ge0$ 确定。要求 $\Pr\{\text{第 }i\text{ 类订单从下单到完工的时间}>d_i\}\le\epsilon_i=0$。客户到达时看到菜单 $(p(t),d)$，可选购一项产品，也可离开。同一货品若 $d_i>d_j$，则 $p_i<p_j$。对于每个交期向量 $d$，可行价格 $p\in\mathcal P\subseteq\mathbb R^I$ 的需求像集 $\mathcal L(d)=\{\lambda(p;d):p\in\mathcal P\}\subseteq\mathbb R_+^I$ 为凸集。需求有界，关于价格和交期连续可微，且严格随自身价格下降。固定其他价格与交期时，自身价格趋近某个有限值，本类需求便趋于零。在需求像集上存在反求价格的映射。收入率 $r(\lambda;d)=\lambda^Tp(\lambda;d)$ 关于需求率有界、严格凹、二阶连续可微，并有有限的最大化解。论文还要求沿适当的交期趋零菜单序列具有可微性。

选择非预见的需求率 $\lambda(t)\in\mathcal L(d)$、累计分配工时 $T_i$ 和累计加急单数 $B_i$。同类加工时间独立同分布，均值为 $m_i=1/\mu_i>0$，变异系数平方 $\xi_i$ 有限。各类的单位速率泊松到达时钟 $N_i$ 和服务完成计数的原始过程 $S_i$ 相互独立。各类队列的等候空间不限，共用一个生产资源，同类按到达顺序加工，允许抢占后从中断处继续。各 $T_i$ 从零开始，连续且单调不减，仅在该类有订单时增长。对所有 $0\le s\le t$，有 $\sum_i[T_i(t)-T_i(s)]\le t-s$。累计闲置时间为 $t-\sum_iT_i(t)$。加急使未完工订单立即完工并移出系统，每单费用为 $c_i$。编号满足 $c_1\mu_1\ge\cdots\ge c_I\mu_I$。从 $Q(0)=B(0)=0$ 开始，各类订单数满足

$$Q_i(t)=N_i\!\left(\int_0^t\lambda_i(s)ds\right)-S_i(T_i(t))-B_i(t)\ge0.$$

时刻 $t$ 的各项决策只能利用截至 $t$ 已获得的信息。原始经营目标 (3) 为最大化通常意义下的极限 $\lim_{t\to\infty}t^{-1}\mathbb E[\int_0^t r(\lambda(s);d)ds-c^TB(t)]$。

## 从收入和服务参数得到分类扩散模型

令 $\hat\lambda=\arg\max_{\mathcal L(d)}r$。按 (4)，$\bar\lambda=\arg\max\{r(\lambda;d):\lambda\in\mathcal L(d),\ m^T\lambda=1\}$。假设存在能实现满负荷的非负价格，两组最优解的各分量均为正。定义

$$\Lambda=\sum_i\hat\lambda_i,\quad n=\sqrt\Lambda,\quad \bar\rho_i=m_i\bar\lambda_i,\quad \hat x=\hat\lambda/\Lambda,\quad \tilde\lambda=\bar\lambda/\Lambda,\quad \tilde\mu=\mu/\Lambda,\quad \tilde m_i=1/\tilde\mu_i,$$
$$\tilde d=nd,\quad \tilde c=nc,\quad b_i=\tilde\lambda_i\tilde d_i,\quad \kappa=(\hat\lambda-\bar\lambda)/n.\qquad\text{偏移量见 (11)}$$

式 (5) 对各类需求分别取正部。紧随其后的未编号负荷公式对聚合后的结果取一次正部：

$$\lambda(t)=[\bar\lambda-n\theta(t)]^+=[\hat\lambda-n(\kappa+\theta(t))]^+,\qquad \rho(t)=\left[1-\sum_i\frac{n}{\mu_i}\theta_i(t)\right]^+\quad\text{（原文负荷公式）}.$$

展开采用各类调节后需求均为正且 $n\theta(t)\ll\bar\lambda$ 的前提，在这一范围内加总可得原文负荷公式。近似针对市场规模与加工速率成比例增大、资源接近满负荷的系统。交期的绝对长度适中，相对于单笔加工时间较长。两组名义需求均为 $\Lambda$ 量级，其差按 $n$ 的尺度衡量。

定义 $\tilde r(x;\tilde d)=r(\Lambda x;\tilde d/n)/\Lambda$。在 $\hat x$ 处有 $\nabla_x\tilde r(\hat x;\tilde d)=0$。引出 (12) 的原量纲收入展开为

$$\begin{aligned}r(\lambda(t);d)&=\Lambda\tilde r\bigl([\hat x-(\kappa+\theta(t))/n]^+;\tilde d\bigr)\\&=\Lambda\tilde r(\hat x;d)-(\kappa+\theta(t))^TA(\kappa+\theta(t))+o(1),\\ A&=-\tfrac12\nabla_x^2\tilde r(\hat x;\tilde d).\end{aligned}$$

第二行常数项的交期在原文中印为原量纲的 $d$。归一化收入的定义和海森矩阵均采用 $\tilde d$。

取 $Z=Q/n$，$Y_i=n(\bar\rho_it-T_i)$，$D=B/n$，$M=\operatorname{diag}(\tilde\mu_i)$，$\Sigma=\operatorname{diag}(\sqrt{\tilde\lambda_i(1+\xi_i)})$。到达和服务分别贡献方差率 $\tilde\lambda_i$ 和 $\tilde\lambda_i\xi_i$。信息流由几乎必然从零开始的 $I$ 维标准布朗运动 $X$ 生成。式 (6)–(10) 要求

$$dZ=-\theta\,dt+\Sigma\,dX+M\,dY-dD,\qquad Z(0)=0,\qquad 0\le Z(t)\le b\quad(t\ge0).$$

选择取值于 $[-K,K]^I$ 的非预见、可测的平稳马尔可夫分类漂移，以及适应上述信息流、路径右连续且有左极限的工时分配和加急过程 $Y,D$。各 $D_i$ 和总闲置量 $L=\sum_iY_i$ 均从零开始，连续且单调不减。单个类别的工时分配偏差可以下降。分类目标 (13) 最小化

$$\limsup_{t\to\infty}t^{-1}\mathbb E\left[\int_0^t(2\kappa^TA\theta(s)+\theta(s)^TA\theta(s))ds+\tilde c^TD(t)\right].$$

固定任一可行漂移时，(17) 在可行的 $Y,D$ 中最小化 $\limsup_{t\to\infty}t^{-1}\mathbb E[\tilde c^TD(t)]$。

## 平稳工作量决策

定义 $W=\tilde m^TZ$，$U=\tilde m^TD$，$H=\tilde w=\tilde m^Tb$，$a=\alpha_w=(\tilde m^TA^{-1}\tilde m)^{-1}>0$，$k=\kappa_w=\tilde m^T\kappa$，$g=\tilde c_I\tilde\mu_I=c_I\mu_I/n$，$q=\sigma_w^2=\sum_i\tilde m_i^2\tilde\lambda_i(1+\xi_i)$。选择一条非预见、可测的平稳马尔可夫规则 $\psi:[0,H]\to[-K',K']$，最小化

$$J(\psi)=\limsup_{t\to\infty}\frac1t\mathbb E\left[\int_0^t a\,[\psi(W(s))+k]^2ds+gU(t)\right].\tag{26}$$

取 $W(0)=L(0)=U(0)=0$。对所有 $t\ge0$，要求

$$0\le W(t)\le H,\tag{16}$$
$$dW(t)=-\psi(W(t))dt+\sqrt q\,dX_w(t)+dL(t)-dU(t),\tag{25}$$
$$\int_0^t\mathbf1_{\{W(s)>0\}}dL(s)=0,\qquad \int_0^t\mathbf1_{\{W(s)<H\}}dU(s)=0.\tag{18}$$

第 3.3 节把 (25) 中按时刻书写的动作改写为当前工作量的函数。在包括端点在内的每个状态，整个动作区间都可用。两端推回量连续且单调不减，由反射条件确定。下端反射的直接费用为零。投影分类过程可得 $N_w=\tilde m^T\Sigma X$，$[N_w]_t=qt$，且 $\tilde m^TM=\mathbf1^T$。物理第 7 页称 $X_w$ 为标准布朗运动，同时又写其无穷小方差为 $q$。当 $q>0$ 时，取原信息流中的 $X_w=N_w/\sqrt q$。于是逐路径有 $\sqrt q X_w=N_w$，且 $[X_w]_t=t$，$[W]_t=qt$。若再将 $q$ 用作驱动过程自身的方差率，将得到工作量方差率 $q^2$。

在给定费用排序下，(19)–(20) 给出 $D_i=0\ (i\ne I)$，$D_I=\tilde\mu_IU$；当 $H>0$ 时，$Z_i=b_iW/H$。按最小剩余裕量排产，在 $b_i>0$ 的类别中保持 $Z_i/b_i=W/H$。给定 $u=\tilde m^T\theta$，(22) 在该聚合等式下最小化分类运行成本，得 $\theta(u)=aA^{-1}\tilde m(u+k)-\kappa$。(30) 取 $u=\psi^*(w)$。再由 (5) 和反需求关系求出需求率及价格。积分 (6) 得 $Y_i=\tilde m_i[Z_i-Z_i(0)+\int_0^t\theta_i(s)ds-(\Sigma X)_i+D_i]$，各类求和即为 $L$。这一重构直接来自分类方程，无须解释脚注转引的电子附录公式中未定义的 $\Theta$。

原文 (22) 的最小化式没有列入分类盒约束。论文未给出 $K$ 与 $K'$ 的一般换算公式。在十个生成输入上，仿射重构在整个标量动作区间内均符合分类界限和需求可行域。代回可得原分类运行成本 $a(u+k)^2-\kappa^TA\kappa$。(23) 将常数项前的符号印为正号。论文在 (24) 中移去常数，所选目标 (26) 按其显示的平方项及上端推回量计费。

## 合成输入族

各类商品彼此不同，价格域为 \([0,P]^I\)，需求为 \(\lambda_i=T_i(\ell)(1-p_i/P)\)，其中 \(T_i(\ell)=B_i/(1+\ell_i)\)。在给定交期下，\(T_i(d)=2Ns_i\)、\(\sum_i s_i=1\)、\(N=n^2\)、\(\mu_i=N\rho\)。以各实例的数据计算名义优化、标量成本及合法动作界。所报策略须对包括两个反射端点在内的每个工作量给出可行动作。对照全部允许的策略，验证最低长期平均扩散成本，并报告尚存的数值区间。加急订单的换算使用实例给出的类别和服务尺度。

模型见 Çelik 与 Maglaras（2008）PDF 第 3 至 9 页，包括式（16）、（18）、（25）、（26）和（30）。
