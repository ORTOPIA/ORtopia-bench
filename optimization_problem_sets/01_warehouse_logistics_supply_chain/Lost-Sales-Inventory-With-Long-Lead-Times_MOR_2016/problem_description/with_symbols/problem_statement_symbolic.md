# Finite-horizon lost-sales inventory policy optimization

## Source problem

Let $T$ be the ordering horizon and $L$ the constant lead time, in integer periods with $T>L>0$. Let $h>0$ be the holding cost per unit per period and $c>0$ the penalty per unit of lost demand. Write $H=T+L$. Period demands $D_1,\ldots,D_H$ are independent with common law $\mathcal D$. For $D\sim\mathcal D$, demand is nonnegative almost surely, is not almost surely constant, and satisfies $\mathbb E[D^3]<\infty$.

The decision is a policy $\pi\in\Pi$. In each $t=1,\ldots,T$ it selects the order $a_t$ as a possibly random function only of $(T,t,I_t,\mathbf x_t,L,h,c,\mathcal D)$. Here $I_t$ is on-hand inventory before the current receipt and $\mathbf x_t=(x_{1,t},\ldots,x_{L,t})$ is the opening vector of outstanding orders. The planner first receives $x_{1,t}$, then places $a_t$ before observing $D_t$. The pipeline advances and the order is appended. Only then is demand realized. It is independent of $I_t+x_{1,t}$. The choice cannot use future demand realizations.

For every $t=1,\ldots,H$ the system satisfies

$$x_{i,t+1}=x_{i+1,t}\quad(1\le i<L),\qquad x_{L,t+1}=a_t,\qquad a_t=0\quad\text{for }T<t\le H.$$

The order $a_t$ and the appended slot are the same quantity. Its receipt is at $t+L$. With $y_t=I_t+x_{1,t}-D_t$, $y^+=\max(y,0)$ and $y^-=\max(-y,0)$,

$$I_{t+1}=y_t^+,\qquad N_t=y_t^-,\qquad C_t=hI_{t+1}+cN_t.$$

Unsatisfied demand $N_t$ is lost. Inventory and loss are nonnegative, $I_{t+1}N_t=0$, and cost is incurred at the end of the period. The final transition produces $I_{H+1}$. For each policy, the source defines $\{N_t^\pi,C_t^\pi,I_t^\pi,\mathbf x_t^\pi:1\le t\le H\}$ on a common probability space. Equation (1) is

$$\operatorname{OPT}(L,T)=\inf_{\pi\in\Pi}\sum_{t=L+1}^{H}\mathbb E[C_t^\pi]=\inf_{\pi\in\Pi}\mathbb E\!\left[\sum_{t=L+1}^{H}C_t^\pi\right].$$

The expectation includes random decisions. Costs in $1,\ldots,L$ are determined by the initial pipeline and demand and are omitted from the sum. The full range $L+1,\ldots,T+L$ is charged, including $T,\ldots,T+L$. The last permitted order arrives at $H$. Orders after $T$ could arrive only after the charged horizon and are prescribed to be zero. Section 2, physical pages 4–5, gives the problem. Physical page 7, equations (2)–(3), also confirms the signs in the inventory and loss relations.

## Printed initial conditions and domain

The printed conditions are $I_0=0$ and $\mathbf x_0=\mathbf 0\in\mathbb R^L$. Section 2 starts its operating variables and decisions at $1$ and leaves the bridge to $(I_1,\mathbf x_1)$ unspecified. No period-zero decision is given. Inventory, orders, and pipeline entries denote quantities of goods. Section 2 leaves the formal order-quantity set and integrality unspecified. The decision $\pi$ is a rule. The bound in Lemma 3 on physical page 8 applies to a particular optimal policy. The constant-order comparison and its stability conditions on physical pages 5–8 concern a separate analysis.

## First operating state for the generated family

Here $L=1$ and $\Pr(D=0)=\Pr(D=b)=1/2$, $b>0$. For the paper’s policy at rate $r=0$, the stationary supremum $\sup_{k\ge0}(-\sum_{j=1}^k D_j)$ is zero, including the empty sum. Its first and subsequent orders are zero. The stationary law on physical page 8 at $I_{L+2}$ gives $I_3=0$ almost surely. Put $A_t=I_t+x_{1,t}$. From the recursion and independence,

$$\Pr(I_{t+1}>0)\ \ge\ \Pr(D_t=0)\Pr(A_t>0).$$

Apply this at $t=2$ and then at $t=1$, using $I_2\le A_2$. This gives $A_1=0$ under the zero-rate policy and hence $C_1=cD_1$. The policy-independent first-period cost statement on physical page 5 transfers this identity to every policy with the same initial pipeline and demand. On $D_1=0$ it gives $hA_1=0$. Independence, $h>0$, and nonnegative components yield $I_1=x_{1,1}=0$ almost surely for each policy. This derives the operating root for these inputs separately from the printed conditions.

## Benchmark decision and certificate

Each input has \(L=1\) with a specified positive demand amount \(b\) and \(\Pr(D=0)=\Pr(D=b)=1/2\). The ordering horizons of the small, medium and large groups are respectively 4, 3 and 17. Their positive demand amounts, in instance order, are (1, 9, 8), (1, 10, 7, 3) and (2, 4, 9). Keep the continuous order domain and use the first operating state derived above. Report an admissible policy and its expected cost, accounting for both demand outcomes after each chosen order. Verify the value against a lower bound over all nonanticipating nonnegative-real order policies. If a reduced action set is used for computation, its equivalence for the stated input must be justified.
