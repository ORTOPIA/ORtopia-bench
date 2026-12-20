# 双端反射工作量的平稳需求控制

产品 $i=1,\ldots,I$ 由货品与预先承诺的交期 $d_i\ge0$ 确定。要求 $\Pr\{\text{第 }i\text{ 类订单从下单到完工的时间}>d_i\}\le\epsilon_i=0$。客户到达时看到菜单 $(p(t),d)$，可选购一项产品，也可离开。同一货品若 $d_i>d_j$，则 $p_i<p_j$。对于每个交期向量 $d$，可行价格 $p\in\mathcal P\subseteq\mathbb R^I$ 的需求像集 $\mathcal L(d)=\{\lambda(p;d):p\in\mathcal P\}\subseteq\mathbb R_+^I$ 为凸集。需求有界，关于价格和交期连续可微，且严格随自身价格下降。固定其他价格与交期时，自身价格趋近某个有限值，本类需求便趋于零。在需求像集上存在反求价格的映射。收入率 $r(\lambda;d)=\lambda^Tp(\lambda;d)$ 关于需求率有界、严格凹、二阶连续可微，并有有限的最大化解。假定沿适当的交期趋零菜单序列具有可微性。

选择非预见的需求率 $\lambda(t)\in\mathcal L(d)$、累计分配工时 $T_i$ 和累计加急单数 $B_i$。同类加工时间独立同分布，均值为 $m_i=1/\mu_i>0$，变异系数平方 $\xi_i$ 有限。各类的单位速率泊松到达时钟 $N_i$ 和服务完成计数的原始过程 $S_i$ 相互独立。各类队列的等候空间不限，共用一个生产资源，同类按到达顺序加工，允许抢占后从中断处继续。各 $T_i$ 从零开始，连续且单调不减，仅在该类有订单时增长。对所有 $0\le s\le t$，有 $\sum_i[T_i(t)-T_i(s)]\le t-s$。累计闲置时间为 $t-\sum_iT_i(t)$。加急使未完工订单立即完工并移出系统，每单费用为 $c_i$。编号满足 $c_1\mu_1\ge\cdots\ge c_I\mu_I$。从 $Q(0)=B(0)=0$ 开始，各类订单数满足

$$Q_i(t)=N_i\!\left(\int_0^t\lambda_i(s)ds\right)-S_i(T_i(t))-B_i(t)\ge0.$$

时刻 $t$ 的各项决策只能利用截至 $t$ 已获得的信息。原始经营目标 为最大化通常意义下的极限 $\lim_{t\to\infty}t^{-1}\mathbb E[\int_0^t r(\lambda(s);d)ds-c^TB(t)]$。

令 $\hat\lambda=\arg\max_{\mathcal L(d)}r$。$\bar\lambda=\arg\max\{r(\lambda;d):\lambda\in\mathcal L(d),\ m^T\lambda=1\}$。假设存在能实现满负荷的非负价格，两组最优解的各分量均为正。定义

$$\Lambda=\sum_i\hat\lambda_i,\quad n=\sqrt\Lambda,\quad \bar\rho_i=m_i\bar\lambda_i,\quad \hat x=\hat\lambda/\Lambda,\quad \tilde\lambda=\bar\lambda/\Lambda,\quad \tilde\mu=\mu/\Lambda,\quad \tilde m_i=1/\tilde\mu_i,$$

$$\tilde d=nd,\quad \tilde c=nc,\quad b_i=\tilde\lambda_i\tilde d_i,\quad \kappa=(\hat\lambda-\bar\lambda)/n.$$

定义 $\tilde r(x;\tilde d)=r(\Lambda x;\tilde d/n)/\Lambda$。在 $\hat x$ 处有 $\nabla_x\tilde r(\hat x;\tilde d)=0$。曲率矩阵为 $A=-\tfrac12\nabla_x^2\tilde r(\hat x;\tilde d)$.

分类需求调节量 $\theta$ 对应的实际需求率为 $\lambda(t)=[\bar\lambda-n\theta(t)]^+$，正部逐分量计算。取 $Z=Q/n$，$Y_i=n(\bar\rho_it-T_i)$，$D=B/n$，$M=\operatorname{diag}(\tilde\mu_i)$，$\Sigma=\operatorname{diag}(\sqrt{\tilde\lambda_i(1+\xi_i)})$。到达和服务分别贡献方差率 $\tilde\lambda_i$ 和 $\tilde\lambda_i\xi_i$。信息流由几乎必然从零开始的 $I$ 维标准布朗运动 $X$ 生成。

$$dZ=-\theta\,dt+\Sigma\,dX+M\,dY-dD,\qquad Z(0)=0,\qquad 0\le Z(t)\le b\quad(t\ge0).$$

选择取值于 $[-K,K]^I$ 的非预见、可测的平稳马尔可夫分类漂移，以及适应上述信息流、路径右连续且有左极限的工时分配和加急过程 $Y,D$。各 $D_i$ 和总闲置量 $L=\sum_iY_i$ 均从零开始，连续且单调不减。单个类别的工时分配偏差可以下降。分类目标 最小化

$$\limsup_{t\to\infty}t^{-1}\mathbb E\left[\int_0^t(2\kappa^TA\theta(s)+\theta(s)^TA\theta(s))ds+\tilde c^TD(t)\right].$$

定义 $W=\tilde m^TZ$，$U=\tilde m^TD$，$H=\tilde w=\tilde m^Tb$，$a=\alpha_w=(\tilde m^TA^{-1}\tilde m)^{-1}>0$，$k=\kappa_w=\tilde m^T\kappa$，$g=\tilde c_I\tilde\mu_I=c_I\mu_I/n$，$q=\sigma_w^2=\sum_i\tilde m_i^2\tilde\lambda_i(1+\xi_i)$。选择一条非预见、可测的平稳马尔可夫规则 $\psi:[0,H]\to[-K',K']$，最小化

$$J(\psi)=\limsup_{t\to\infty}\frac1t\mathbb E\left[\int_0^t a\,[\psi(W(s))+k]^2ds+gU(t)\right].$$

取 $W(0)=L(0)=U(0)=0$。对所有 $t\ge0$，要求

$$0\le W(t)\le H,$$

$$dW(t)=-\psi(W(t))dt+\sqrt q\,dX_w(t)+dL(t)-dU(t),$$

$$\int_0^t\mathbf1_{\{W(s)>0\}}dL(s)=0,\qquad \int_0^t\mathbf1_{\{W(s)<H\}}dU(s)=0.$$

$X_w$ 为标准布朗运动。所有状态均可取整个动作区间中的任一值。$L,U$ 连续且单调不减，分别表示累计闲置量和累计加急工作量。下端反射的直接费用为零。
