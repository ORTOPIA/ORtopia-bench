Infinite-horizon pricing with gain-seeking reference-dependent demand

Let $t\in\mathbb N_0$. The fixed real inputs are the demand intercept $b$, direct price sensitivity $a$, gain and loss sensitivities $\eta^+,\eta^-$, price cap $U$, memory factor $\alpha$, discount factor $\gamma$, and initial reference price $r_0$. They satisfy

$$a,b>0,\qquad 0\le\eta^-<\eta^+,\qquad \frac{b}{2a}\le U\le\frac{b}{a+\eta^-},\qquad 0\le\alpha,\gamma<1,\qquad r_0\in[0,U].$$

Choose a sequence of real prices $(p_t)_{t\ge0}$. The action bound and state transition in every period are

$$0\le p_t\le U,\qquad r_{t+1}=\alpha r_t+(1-\alpha)p_t.$$ 

The recursion determines $r_t\in[0,U]$. At state $r$ and price $p$, demand is

$$D(r,p)=b-ap+\eta^+\max\{r-p,0\}+\eta^-\min\{r-p,0\}.$$

The gain term applies for $p<r$, the loss term for $p>r$, and $D(p,p)=b-ap$. Marginal cost is zero, so $\Pi(r,p)=pD(r,p)$. Find an attaining sequence and the value

$$V(r_0)=\max_{(p_t)_{t\ge0}\in[0,U]^{\mathbb N_0}}\sum_{t=0}^{\infty}\gamma^t\Pi(r_t,p_t),\qquad 0^0=1.$$

Equivalently, an attaining feedback rule selects a maximizer at each state in

$$V(r)=\max_{p\in[0,U]}\bigl\{pD(r,p)+\gamma V\bigl(\alpha r+(1-\alpha)p\bigr)\bigr\},\qquad r\in[0,U].$$

Starting from the given $r_0$, apply this rule and the transition to recover the prices. When $\gamma=0$, the first price maximizes $pD(r_0,p)$ and any feasible continuation attains the same total.