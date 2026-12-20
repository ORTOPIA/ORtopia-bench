# 有限期失销库存系统的订货策略优化

以 $T$ 表示订货期限，$L$ 表示固定提前期，二者均按整数个周期计算，且 $T>L>0$。单位货物每期的持有成本为 $h>0$，每单位失销的罚成本为 $c>0$。记 $H=T+L$。各期需求 $D_1,\ldots,D_H$ 独立同分布，共同分布为 $\mathcal D$。若 $D\sim\mathcal D$，则 $D$ 几乎必然非负，不是几乎必然的常数，且 $\mathbb E[D^3]<\infty$。

初始现货和在途量为 $I_0=0,\ \mathbf x_0=\mathbf0$，订货量 $a_t\in\mathbb R_+$。

决策变量是订货策略 $\pi\in\Pi$。在 $t=1,\ldots,T$，订货量 $a_t$ 只能是 $(T,t,I_t,\mathbf x_t,L,h,c,\mathcal D)$ 的函数，允许该函数作随机选择。$I_t$ 是当期收货前的期初现货，$\mathbf x_t=(x_{1,t},\ldots,x_{L,t})$ 是期初在途订货向量。先接收 $x_{1,t}$，再在观察 $D_t$ 之前下单，将其余在途量前移并把新订单接到队尾，随后需求才实现。$D_t$ 与 $I_t+x_{1,t}$ 独立。策略不能使用尚未实现的需求。

对每个经营期 $t=1,\ldots,H$，有

$$x_{i,t+1}=x_{i+1,t}\quad(1\le i<L),\qquad x_{L,t+1}=a_t,\qquad a_t=0\quad(T<t\le H).$$

$a_t$ 就是追加到队尾的数量，在 $t+L$ 期到货。令 $y_t=I_t+x_{1,t}-D_t$，取 $y^+=\max(y,0)$、$y^-=\max(-y,0)$，则

$$I_{t+1}=y_t^+,\qquad N_t=y_t^-,\qquad C_t=hI_{t+1}+cN_t.$$

$N_t$ 为当期流失的需求。结存与失销量非负，且 $I_{t+1}N_t=0$。成本在当期结束、下期开始前发生，最后一次转移产生 $I_{H+1}$。对给定策略，$\{N_t^\pi,C_t^\pi,I_t^\pi,\mathbf x_t^\pi:1\le t\le H\}$ 定义在同一概率空间上。目标为

$$\operatorname{OPT}(L,T)=\inf_{\pi\in\Pi}\sum_{t=L+1}^{H}\mathbb E[C_t^\pi]=\inf_{\pi\in\Pi}\mathbb E\!\left[\sum_{t=L+1}^{H}C_t^\pi\right].$$

期望同时涵盖需求随机性和策略随机性。第 $1,\ldots,L$ 期的成本由初始在途量和需求决定，不计入目标。完整计费范围是第 $L+1,\ldots,T+L$ 期。最后允许下达的订单在第 $H$ 期到货。第 $T$ 期以后的订单只能在计费期结束后到货，故统一规定其数量为零。
