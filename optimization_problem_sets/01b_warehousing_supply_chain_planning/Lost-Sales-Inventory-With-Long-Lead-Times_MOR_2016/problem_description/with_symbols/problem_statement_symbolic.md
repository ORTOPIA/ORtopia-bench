# Finite-horizon lost-sales inventory policy optimization

Let $T$ be the ordering horizon and $L$ the constant lead time, in integer periods with $T>L>0$. Let $h>0$ be the holding cost per unit per period and $c>0$ the penalty per unit of lost demand. Write $H=T+L$. Period demands $D_1,\ldots,D_H$ are independent with common law $\mathcal D$. For $D\sim\mathcal D$, demand is nonnegative almost surely, is not almost surely constant, and satisfies $\mathbb E[D^3]<\infty$.

Initial inventory and outstanding quantities are $I_0=0,\ \mathbf x_0=\mathbf0$, and orders satisfy $a_t\in\mathbb R_+$.

The decision is a policy $\pi\in\Pi$. In each $t=1,\ldots,T$ it selects the order $a_t$ as a possibly random function only of $(T,t,I_t,\mathbf x_t,L,h,c,\mathcal D)$. Here $I_t$ is on-hand inventory before the current receipt and $\mathbf x_t=(x_{1,t},\ldots,x_{L,t})$ is the opening vector of outstanding orders. The planner first receives $x_{1,t}$, then places $a_t$ before observing $D_t$. The pipeline advances and the order is appended. Only then is demand realized. It is independent of $I_t+x_{1,t}$. The choice cannot use future demand realizations.

For every $t=1,\ldots,H$ the system satisfies

$$x_{i,t+1}=x_{i+1,t}\quad(1\le i<L),\qquad x_{L,t+1}=a_t,\qquad a_t=0\quad\text{for }T<t\le H.$$

The order $a_t$ and the appended slot are the same quantity. Its receipt is at $t+L$. With $y_t=I_t+x_{1,t}-D_t$, $y^+=\max(y,0)$ and $y^-=\max(-y,0)$,

$$I_{t+1}=y_t^+,\qquad N_t=y_t^-,\qquad C_t=hI_{t+1}+cN_t.$$

Unsatisfied demand $N_t$ is lost. Inventory and loss are nonnegative, $I_{t+1}N_t=0$, and cost is incurred at the end of the period. The final transition produces $I_{H+1}$. For each policy, define $\{N_t^\pi,C_t^\pi,I_t^\pi,\mathbf x_t^\pi:1\le t\le H\}$ on a common probability space. The objective is

$$\operatorname{OPT}(L,T)=\inf_{\pi\in\Pi}\sum_{t=L+1}^{H}\mathbb E[C_t^\pi]=\inf_{\pi\in\Pi}\mathbb E\!\left[\sum_{t=L+1}^{H}C_t^\pi\right].$$

The expectation includes random decisions. Costs in $1,\ldots,L$ are determined by the initial pipeline and demand and are omitted from the sum. The full range $L+1,\ldots,T+L$ is charged, including $T,\ldots,T+L$. The last permitted order arrives at $H$. Orders after $T$ could arrive only after the charged horizon and are prescribed to be zero.
