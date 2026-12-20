# 交期承诺下的平稳工作量控制

一家按订单生产的企业经营 $I$ 类产品。每一类 $i$ 由货品和预先承诺的交期 $d_i\ge0$ 确定，订单的完成时间超过该交期的概率为零。企业通过调节需求控制未完工订单的总工作量。需要选择一条仅依赖当前工作量的平稳反馈规则，使长期平均成本最低。

各类订单按非齐次泊松过程到达。同类订单的加工时间独立同分布，均值为 $1/\mu_i>0$，变异系数平方为有限值 $\xi_i$。各类的到达与加工原始过程相互独立。每单加急费用为 $c_i$，类别按 $c_1\mu_1\ge\cdots\ge c_I\mu_I$ 编号。

给定交期向量 $d$ 和可行价格集合 $\mathcal P$，可实现的需求率集合 $\mathcal L(d)=\{\lambda(p;d):p\in\mathcal P\}\subseteq\mathbb R_+^I$ 为凸集。需求关于价格和交期有界且连续可微，各类需求随自身价格严格递减。其他价格固定时，随着该类价格趋近某个有限值，该类需求趋于零。同一货品的交期越长，价格越低。逆需求 $p(\lambda;d)$ 存在，单位时间收入 $r(\lambda;d)=\lambda^\top p(\lambda;d)$ 有界、严格凹、二阶连续可微，并存在有限最大化解。

记 $\hat\lambda$ 为不受产能限制时收入最高的需求率向量，$\bar\lambda$ 为满负荷时收入最高的需求率向量。存在使产能恰好用尽的非负价格向量，且两组名义需求率的每个分量均严格为正。定义

$$\hat\lambda=\arg\max_{\lambda\in\mathcal L(d)}r(\lambda;d),\qquad \bar\lambda=\arg\max_{\lambda\in\mathcal L(d),\ \sum_i\lambda_i/\mu_i=1}r(\lambda;d),\qquad \Lambda=\sum_i\hat\lambda_i.$$

市场规模 $\Lambda$ 确定下列缩放量和工作量权重 $\tilde m_i$。

$$\tilde\lambda=\bar\lambda/\Lambda,\qquad \tilde\mu_i=\mu_i/\Lambda,\qquad \tilde m_i=1/\tilde\mu_i,\qquad \tilde d=\sqrt\Lambda\,d,\qquad \tilde c=\sqrt\Lambda\,c.$$

令 $\tilde r(x;\tilde d)=r(\Lambda x;\tilde d/\sqrt\Lambda)/\Lambda$，$\hat x=\hat\lambda/\Lambda$，且 $\nabla_x\tilde r(\hat x;\tilde d)=0$。收入曲率矩阵 $A$、需求偏移向量 $\kappa$ 和各类积压上限 $b_i$ 为

$$A=-\tfrac12\nabla_x^2\tilde r(\hat x;\tilde d),\qquad \kappa=(\hat\lambda-\bar\lambda)/\sqrt\Lambda,\qquad b_i=\tilde\lambda_i\tilde d_i.$$

工作量上限、方差率、损失系数和偏移量分别为

$$\tilde w=\tilde m^\top b,\quad \sigma_w^2=\sum_i(1+\xi_i)\tilde m_i^2\tilde\lambda_i,\quad \alpha_w=(\tilde m^\top A^{-1}\tilde m)^{-1}>0,\quad \kappa_w=\tilde m^\top\kappa.$$

工作量 $W(t)$ 是各类缩放积压量以 $\tilde m_i$ 为权重的总和。给定动作界限 $K'$，选择非预见、可测的平稳马尔可夫规则 $\psi:[0,\tilde w]\to[-K',K']$。设 $X_w$ 为标准布朗运动，$L(t)$ 为累计闲置量，$U(t)$ 为累计加急工作量。对所有 $t\ge0$，要求

$$W(0)=L(0)=U(0)=0,\qquad 0\le W(t)\le\tilde w,$$

$$dW(t)=-\psi(W(t))\,dt+\sigma_w\,dX_w(t)+dL(t)-dU(t).$$

$L,U$ 连续且单调不减，分别只能在工作量达到下界和上界时增加，满足

$$\int_0^t\mathbf1_{\{W(s)>0\}}\,dL(s)=0,\qquad \int_0^t\mathbf1_{\{W(s)<\tilde w\}}\,dU(s)=0.$$

每单位加急工作量的费用为 $\tilde c_I\tilde\mu_I$，闲置不直接计费。企业的目标为

$$\min_{\psi}\ \limsup_{t\to\infty}\frac1t\,\mathbb E\!\left[\int_0^t\alpha_w\bigl(\psi(W(s))+\kappa_w\bigr)^2\,ds+\tilde c_I\tilde\mu_I\,U(t)\right].$$
