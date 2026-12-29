# Online acceptance and probing with two budgets

## Decisions and observations

One item arrives each period. Observe its public type and either reject it, accept it immediately or probe it. A probe reveals the reward subtype before the acceptance decision. Rejecting yields zero. Each probe consumes one probe unit, even on rejection. Each acceptance consumes one acceptance unit and earns the realized reward. Neither remaining budget may become negative.

Let $t$ count down from $T$ to one. The remaining budgets are $h,b$ with initial values $H,B$. Public type $j$ has probability $p_j$. Given this type, subtype $k$ occurs with probability $q_{jk}$ and reward $r_{jk}$, with mean $\bar r_j=\sum_k q_{jk}r_{jk}$. Subtype draws are conditionally independent given the public sequence.

## Small and medium instances

Maximize expected total reward over the input distribution. Specify the first action for each reachable combination of periods remaining, remaining budgets and current public type. After a probe, specify acceptance or rejection for every possible subtype. The same observed state must induce the same decision. Also give the actions on the supplied trajectory in execution order. The stored trajectory is indexed by periods remaining, so its last entry is processed first.

$$
\max_{\pi}\ \mathbb E\!\left[\sum_{t=1}^T A_t r_{J_t K_t}\right],
\qquad h'=h-A_t,\quad b'=b-P_t,\quad h',b'\ge0.
$$

$A_t,P_t$ are the indicators of acceptance and probing. $J_t,K_t$ are the public type and subtype. In the small instance, joint probabilities enumerate public sequences lexicographically in execution order. Use the given conditional probabilities and rewards.

In the medium instance public draws are independent. With $n$ types, input seed $s$, and zero-based index $i=j-1$, set $D=2^{\lceil\log_2(2n)\rceil}$ and $u=(i+s)\bmod n$. The two rewards are equiprobable.

$$
p_j=\frac{\lfloor D/n\rfloor+\mathbf 1\{u<D\bmod n\}}{D},
\qquad (r_{j1},r_{j2})=(-2-u/D,\ 4+3u/D).
$$

## Large instance with a known public sequence

The primary task is to minimize the initial upper bound on the conditional optimal expected reward given the entire public sequence. Future subtypes remain hidden. At each state the bound must cover rejection, immediate acceptance and every permitted contingent decision after probing. It is zero at the end or when no acceptance units remain. Cap each excess budget at the number of periods left when indexing states.

Write $V=V_t(h,b)$ and $W=V_{t-1}$. Let $j$ be the current type on the given sequence. The following conditions apply for $t,h>0$ and omit the last row when $b=0$.

$$
\begin{aligned}
&\min\ V_T(H,B),\quad V\ge0,\quad V\ge W(h,b),\\
&V\ge \bar r_j+W(h-1,b),\\
&V\ge \sum_k q_{jk}\max\{W(h,b-1),\,r_{jk}+W(h-1,b-1)\}.
\end{aligned}
$$

## Separate online decisions for the large instance

For the separate online trajectory, the current type is unknown when choosing the allocation. Use the remaining budgets and the expected type counts before observing the next arrival. Each type splits its mass into rejection, direct acceptance and probing with a reward threshold. Each threshold accepts an upper tail of the ordered subtypes. Exclude the empty and full tails, which are represented by rejection and direct acceptance.

Let $x_{ja}\ge0$ be the mass assigned to alternative $a$. Its acceptance probability, probe indicator and expected reward are $(u_{ja},v_{ja},g_{ja})$. Rejection gives $(0,0,0)$, direct acceptance gives $(1,0,\bar r_j)$ and a probe with acceptance set $S$ gives $(\sum_{k\in S}q_{jk},1,\sum_{k\in S}q_{jk}r_{jk})$.

$$
\begin{aligned}
\max_{x\ge0}\quad &\sum_{j,a}g_{ja}x_{ja}\\
&\sum_a x_{ja}=tp_j,\quad \sum_{j,a}u_{ja}x_{ja}\le h,\quad
 \sum_{j,a}v_{ja}x_{ja}\le b .
\end{aligned}\tag{7}
$$

The resource prices $\lambda,\mu\ge0$ must certify the allocation by equality of primal and dual values.

$$
\sum_{j,a}g_{ja}x_{ja}=\lambda h+\mu b+
\sum_j tp_j\max_a (g_{ja}-\lambda u_{ja}-\mu v_{ja}).
$$

Once the public type is observed, choose the largest of the reject, total probe and direct-accept masses, breaking ties in that order. After a probe, accept only if the probe mass that accepts the observed subtype exceeds the mass that rejects it. The realized online reward is recorded separately from the conditional bound.
