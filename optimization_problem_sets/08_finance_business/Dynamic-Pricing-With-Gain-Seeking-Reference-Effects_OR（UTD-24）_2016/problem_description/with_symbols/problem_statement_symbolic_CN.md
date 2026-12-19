具有趋利型参考价格效应的无限期定价

令 $t\in\mathbb N_0$ 表示期数。给定实数参数，包括需求截距 $b$、直接价格敏感系数 $a$、对感知折扣和感知加价的敏感系数 $\eta^+,\eta^-$、价格上限 $U$、记忆系数 $\alpha$、折现因子 $\gamma$ 以及初始参考价 $r_0$。它们满足

$$a,b>0,\qquad 0\le\eta^-<\eta^+,\qquad \frac{b}{2a}\le U\le\frac{b}{a+\eta^-},\qquad 0\le\alpha,\gamma<1,\qquad r_0\in[0,U].$$

企业选择实数售价序列 $(p_t)_{t\ge0}$。每一期的售价约束和参考价更新式为

$$0\le p_t\le U,\qquad r_{t+1}=\alpha r_t+(1-\alpha)p_t.$$

由此递推得到各期参考价 $r_t\in[0,U]$。参考价为 $r$、售价为 $p$ 时，需求为

$$D(r,p)=b-ap+\eta^+\max\{r-p,0\}+\eta^-\min\{r-p,0\}.$$

$p<r$ 时使用感知折扣项，$p>r$ 时使用感知加价项，两价相等时 $D(p,p)=b-ap$。边际成本为零，故当期利润为 $\Pi(r,p)=pD(r,p)$。求达到最大值的售价序列及其目标值

$$V(r_0)=\max_{(p_t)_{t\ge0}\in[0,U]^{\mathbb N_0}}\sum_{t=0}^{\infty}\gamma^t\Pi(r_t,p_t),\qquad 0^0=1.$$

也可以用反馈定价规则给出最优解。对每个参考价，在下式中选取达到最大值的售价

$$V(r)=\max_{p\in[0,U]}\bigl\{pD(r,p)+\gamma V\bigl(\alpha r+(1-\alpha)p\bigr)\bigr\},\qquad r\in[0,U].$$

从给定的 $r_0$ 出发，依次应用该规则和参考价更新式，即可确定各期售价。当 $\gamma=0$ 时，首期售价使 $pD(r_0,p)$ 最大，此后的任何可行售价序列都得到相同的总利润现值。