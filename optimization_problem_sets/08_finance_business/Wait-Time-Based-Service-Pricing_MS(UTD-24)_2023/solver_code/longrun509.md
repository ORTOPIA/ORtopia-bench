# P0509. Continuous-time optimal pricing

## Model and reachable workloads

Let the arrival rate be $\lambda>0$, the service cap $C$, the utility
$U(t)=at-t^2/2$ on $[0,C]$, and the waiting cost $cw$ with $c>0$.
The two parameter pairs $(a,\lambda)$ are $(35/8,1)$ and $(9/2,9/8)$.
Both have $C=3$ and $c=1/4$. The proof uses
$1\le C<a<2C$ and $\lambda(a-1)/(1+\lambda)>a-C$.
The workload starts at zero. It drains at unit speed whenever positive,
and jumps at an arrival by the service time the customer buys.
The objective is the liminf of expected cumulative revenue divided by
elapsed time. All predictable prices in $[0,a]$ are allowed.

At price $p$ an entering customer chooses $\min(C,a-p)$. A customer
joins at zero net surplus. For an interior service time $0<t<C$ the only
inducing price is $p=a-t$, and admission requires $t^2/2\ge cw$.
At $t=C$ the feasible prices satisfy both $p\le a-C$ and
$pC\le U(C)-cw$. For fixed $t$ the highest feasible price maximizes
payment and leaves the state transition unchanged. Offering $p=a$
always produces zero service and zero payment, including the tie at
$w=0$.

Put $W=U(C)/c$, $B=W+C$, and $l(w)=\sqrt{2cw}$. Above $W$ no
positive sale is possible. At $W$ a free service of length $C$ is
possible, so $[0,B]$ contains every reachable workload under every
allowed policy. For $w\le W$, the service alternatives and their
largest payments are
$$
\begin{aligned}
t&=0,                 &R(w,0)&=0,\\
l(w)\le t&<C,\ t>0,    &R(w,t)&=(a-t)t,\\
t&=C,                  &R(w,C)&=\min\{(a-C)C,U(C)-cw\}.
\end{aligned}
$$
Denote this set of durations by $A(w)$, and set $A(w)=\{0\}$ for
$w>W$. When $l(w)\le C$, the cap payment equals $(a-C)C$, so the
positive-service maximization uses the continuous quadratic on the
closed interval $[l(w),C]$ (including zero when $w=0$). When $l(w)>C$
and $w\le W$, only the cap and zero are available. The feasible sets
shrink with $w$, and the payment at a common duration cannot increase.

## Bias derivative and scalar equation

For a continuous function $q$ on $[0,B]$, let
$$
 (\mathcal M q)(w)=\max_{t\in A(w)}
 \left\{R(w,t)-\int_w^{w+t}q(v)\,dv\right\}.
$$
This is the best expected-reward generator jump term per arrival for
the bias $V(w)=-\int_0^w q(v)\,dv$, so $q=-V'$. The maximum includes
rejection. For a trial rate $s\in[0,a]$, solve the backward equation
$$
 q_s(w)=s-\lambda(\mathcal M q_s)(w),\qquad 0\le w\le B.
 \tag{1}
$$
The tail $q_s=s$ on $[W,B]$ is consistent with (1). At $W$ the cap
would give a jump term $-sC\le0$.

To prove existence and uniqueness, start with $q^{(0)}\equiv s$ and
iterate $q^{(n+1)}=\mathcal T_s q^{(n)}$ where
$\mathcal T_s q=s-\lambda\mathcal M q$. The map preserves continuity
on the closed space of continuous functions equal to $s$ on $[W,B]$.
Indeed, the interval of interior durations varies continuously until it
collapses to the cap, the two payments agree there, and the cap has
nonpositive jump term in the limit at $W$. For any two iterates or
candidate functions $u,v$,
$$
 |(\mathcal T_s u)(w)-(\mathcal T_s v)(w)|
 \le\lambda\int_w^B |u(y)-v(y)|\,dy.
$$
After $n$ steps the pointwise bound is
$\|u-v\|_\infty\lambda^n(B-w)^n/n!$. Applied to successive iterates
this gives a summable bound, hence uniform convergence to a continuous
solution. Applied to two solutions it proves uniqueness.

The map is order preserving in $q$. It also maps nondecreasing
functions of $w$ to nondecreasing functions, by the nested feasible
sets, the payment monotonicity and the ordering of the integrals on
translated intervals. Thus $q_s$ is nondecreasing in $w$ and
$q_s\le s$. Comparing iterations with initial values $s_2>s_1$ gives
$q_{s_2}-q_{s_1}\ge s_2-s_1$ everywhere. Iterating the integral
inequality with the additional constant $s_2-s_1$ bounds this
difference above by $(s_2-s_1)e^{\lambda(B-w)}$.

Consequently $s\mapsto q_s(0)$ is continuous and strictly increasing.
At $s=0$ the first iterate is nonpositive everywhere and negative at
zero, and subsequent iterates decrease pointwise. At $s=a$ the
constant $a$ solves (1) because every admissible payment is at most
$at$. There is a unique $g\in(0,a)$ with
$$
 q_g(0)=0.
 \tag{2}
$$
Write $q=q_g$. In particular $0\le q\le g$. Equation (2) enforces
the idle boundary, where there is no negative workload drift.

## Global verification

For a price $p$, let $t_p(w)$ be the actual service increment after the
participation test. Equations (1) and (2) give the average-reward
Hamilton–Jacobi–Bellman identity on the entire reachable interval,
$$
 g=\mathbf 1_{\{w>0\}}q(w)+
 \lambda\max_{0\le p\le a}
 \{p\,t_p(w)+V(w+t_p(w))-V(w)\}.
 \tag{3}
$$
A measurable maximizer exists. On $l(w)\le C$ the quadratic minus the
integral is strictly concave in duration since $q$ is nondecreasing.
The unique interval maximizer is measurable by continuity on the
varying compact interval. Compare it with the zero option. Elsewhere
the only choices to compare are the cap when available and zero.
Break a tie with the zero option in favor of zero. Converting the
duration to the highest inducing price gives a predictable feedback
when evaluated at pre-arrival workload. Paths are defined recursively
between the almost surely locally finite Poisson arrivals.

For any admissible history-dependent predictable prices, apply the
chain rule between jumps and sum the jump increments of $V$. The
Poisson compensation formula replaces the expectation of the
predictable jump integrand by its time integral times $\lambda$.
Integrability follows from bounded $V$, $V'$ and payments, and
finite mean arrival count on every bounded interval. Using (3) gives
$$
 \mathbb E[\mathrm{revenue\ on}\ [0,T)]
 +\mathbb E[V(w_{T-})]-V(0)\ \le\ gT ,
$$
with equality for the maximizing feedback. The endpoint convention
at deterministic $T$ is immaterial since the probability of a jump
there is zero. Boundedness of $V$ makes its contribution divided by
$T$ vanish. Every admissible policy has limsup expected revenue rate at
most $g$, and the maximizing feedback has a limit equal to $g$. This
proves optimality for the required liminf objective without a
stationarity assumption on competing policies.

## Exact feedback rule and switching points

Offering a one-minute service at price $a-1$ when idle and blocking
while busy gives a regenerative cycle of mean length $1/\lambda+1$
and payment $a-1$. Hence $g\ge\lambda(a-1)/(1+\lambda)>a-C$.
Set
$$
 d=a-g,\qquad b=\frac{d^2}{2c}.
$$
Then $0<d<C$ and $b<C^2/(2c)<W$. For $w\ge b$ every feasible positive
interior duration is at least $d$, so its price is at most $g$. The
cap price is at most $a-C<g$. Iteration from the constant $g$ in (1)
therefore keeps $q_g=g$ on $[b,B]$. Zero service is optimal there,
including at $b$ where duration $d$ ties it. For $w<b$ choose
$l(w)<t<d$. Its net jump term is at least $(d-t)t>0$, so positive
service strictly improves on rejection.

For $0\le w<b$ define $\tau(w)$ by the unique root
$$
 2\tau(w)+q_g(w+\tau(w))=a,\qquad
 d/2\le\tau(w)\le a/2<C .
$$
The left side increases strictly with $\tau$ and brackets $a$ at the
two stated endpoints. The derivative of the jump term in duration is
$a-2t-q_g(w+t)$. It follows that an exact optimal price is
$$
 p^*(w)=
 \begin{cases}
 a-\max\{l(w),\tau(w)\}, & 0\le w<b,\\
 a, & w\ge b .
 \end{cases}
$$
The participation constraint is tight precisely on the portion of
the positive-service region after the switch determined by
$2l(w)+q_g(w+l(w))=a$, including the switch itself. The left side is
continuous and strictly increasing from zero to $2d+g>a$ on $[0,b]$.
Admission at equality is essential on this interval.

An equivalent backward representation uses
$H(w)=\int_w^b(g-q_g(v))\,dv$ for $w<b$ and zero above. Then
$H'=q_g-g$, $H'(0)=-g$, and for $0\le w<b$,
$$
 H'(w)=-\lambda\max\left\{0,\ H(w)+
 \max_{l(w)\le t\le C}\big[(d-t)t-H(w+t)\big]\right\}.
$$
The positive-service maximizer always lies at or above $d/2$.
This representation and (1)–(2) describe the same continuous
policy and rate.

## A rational enclosure of the exact optimum

The symbolic rule in the solution uses (1)–(2). The numerical certificate
is separate. Let $r$ be the final knot value, $\hat b=(a-r)^2/(2c)$,
$A=(a-r)/2$, and $h=\hat b/n$. The verifier checks $a-C<r<a$ and
uses the nondecreasing linear interpolant $u$ of the integer table
divided by its scale, with $u(0)=0$, $u(\hat b)=r$ and $u=r$ on the
tail. Its bias is $-\int_0^w u$. Let
$$
 E(w)=u(w)+\lambda(\mathcal M u)(w)-r.
$$
This is also correct at the idle boundary. The argument for (3) applied
to this bias bounds the optimum between $r+\inf E$ and $r+\sup E$.
For the lower estimate one can use the feedback maximizing the jump
term for $u$ at each pre-arrival state. No restriction to knot workloads,
knot prices, fixed observation times or a finite terminal time is involved.

As in the exact rule, $E=0$ for $w\ge\hat b$ and the positive-service
branch attains the maximum on $[0,\hat b]$, including the tie at
$\hat b$. Let $z_0$ solve $z_0+u(z_0)/2=w+a/2$. This is inversion of
a strictly increasing piecewise affine function, so is exact at
rational knots. Set $t=\max(z_0-w,l(w))$, $z=w+t$. All integrals of
$u$ at rational endpoints use exact trapezoids, including partial cells.
For the participation constraint the verifier rounds $l(w)$ upward by
at most $1/R$, $R=10^{21}$, by integer square root. This gives a
feasible duration after taking the maximum and checking the cap.
The absolute derivative of the jump term with respect to duration is
bounded by $a+2C+r$, so the node upper estimate adds
$\lambda(a+2C+r)/R$. The node lower estimate uses the feasible action.

For the space between knots let $L$ be the largest slope of $u$,
$k=c/A$ and $J=\mathcal M u$. On the unconstrained branch
$J'=u(w)-u(z_0)$, and $z_0(w)$ is 1-Lipschitz. On the constrained branch
$$
 J'=u(w)-u(z)+(a-2l-u(z))l'.
$$
Here $A\le l\le 2A$, $|l'|\le k$, $|l''|\le c^2/A^3$ and
$-2A\le a-2l-u(z)\le0$. The two derivatives agree where the constraint
first binds. Hence the following constant bounds the Lipschitz
constant of $J'$ on the closed interval, using one-sided derivatives
at endpoints:
$$
 M=L(2+k)+(2k+L(1+k))k+2A c^2/A^3 .
$$
On one cell $u$ is affine and the derivative of $E$ is therefore
$\lambda M$-Lipschitz. The linear interpolation error on that cell is
at most $\lambda M h^2/8$ by the quadratic Taylor remainder bound
applied to both endpoints. Expanding the node bounds by this amount
and rounding them outward yields the stored integer enclosure.
Floating point is used to propose a table and to illustrate the policy.
The proof of the enclosure only needs the integer table, rational
parameters and the displayed inequalities. The finite precision
callable does not assert exact equality to the symbolic feedback.
