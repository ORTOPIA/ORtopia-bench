具有趋利型参考价格效应的无限期定价

令 $t\in\mathbb N_0$ 表示期数。给定实数参数，包括需求截距 $b$、直接价格敏感系数 $a$、对感知折扣和感知加价的敏感系数 $\eta^+,\eta^-$、价格上限 $U$、记忆系数 $\alpha$、折现因子 $\gamma$ 以及初始参考价 $r_0$。它们满足

$$a,b>0,\qquad 0\le\eta^-<\eta^+,\qquad \frac{b}{2a}\le U\le\frac{b}{a+\eta^-},\qquad 0\le\alpha,\gamma<1,\qquad r_0\in[0,U].$$

企业选择实数售价序列 $(p_t)_{t\ge0}$。每一期的售价约束和参考价更新式为

$$0\le p_t\le U,\qquad r_{t+1}=\alpha r_t+(1-\alpha)p_t.$$

由此递推得到各期参考价 $r_t\in[0,U]$。参考价为 $r$、售价为 $p$ 时，需求为

$$D(r,p)=b-ap+\eta^+\max\{r-p,0\}+\eta^-\min\{r-p,0\}.$$

$p<r$ 时使用感知折扣项，$p>r$ 时使用感知加价项，两价相等时 $D(p,p)=b-ap$。边际成本为零，故当期利润为 $\Pi(r,p)=pD(r,p)$。求达到最大值的售价序列及其目标值

$$V(r_0)=\max_{(p_t)_{t\ge0}\in[0,U]^{\mathbb N_0}}\sum_{t=0}^{\infty}\gamma^t\Pi(r_t,p_t),\qquad 0^0=1.$$
