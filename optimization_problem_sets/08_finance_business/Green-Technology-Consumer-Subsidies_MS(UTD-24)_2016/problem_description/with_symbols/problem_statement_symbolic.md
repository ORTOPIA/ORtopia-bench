# Minimum expected consumer rebate expenditure with a price-setting supplier

Consider one period, one government and one supplier with full information. The inputs are the unit production cost $c$, common adoption target $\Gamma$, nominal demand function $y$ and law of an additive shock $\epsilon$ with CDF $F$. Salvage value and underage penalty satisfy $v=u=0$. Let $r$ be the rebate per purchase, $p$ the posted price and $q$ planned production. The order of events is $r$, then $(p,q)$, then $\epsilon$ and sales. Define

$$z=p-r,\qquad D(z,\epsilon)=y(z)+\epsilon,\qquad S(r,p,q)=\mathbb E_\epsilon[\min\{q,D(z,\epsilon)\}].$$

Demand depends on prices only through $z$. On its applicable domain $y$ is positive, twice differentiable, decreasing and invertible, with $y(c)<\Gamma$. The shock has mean zero. Write $\mathcal A(r)$ for admissible posted prices and production quantities at rebate $r$. Equation (1) leaves their bounds implicit. In the reviewed physical cases $q\ge0$ and $D\ge0$ almost surely. The decisions are continuous.

For each announced $r$, the supplier chooses a global best response

$$(p_r,q_r)\in\operatorname*{arg\,max}_{(p,q)\in\mathcal A(r)}\{pS(r,p,q)-cq\}.$$

Determine the rebate and its induced response from

$$\mathrm{Exp}^*=\min_{r\ge0}\ rS(r,p_r,q_r)\qquad\text{subject to}\qquad S(r,p_r,q_r)\ge\Gamma.$$

Report $(r,p_r,q_r)$, expected sales, supplier profit and minimum expected expenditure. In the paper’s notation $p_r=p^*(r)$ and $q_r=q^*(p^*(r),r)$.

For the regular interior characterization, let $w=F^{-1}((p-c)/p)$, $K(p)=\mathbb E[\min\{w,\epsilon\}]$ and $f$ be the shock density. Theorem 1 assumes

$$2y'(z)+(p-c)y''(z)+\frac{c^2}{p^3 f(w)}<0.$$

Under its hypotheses the response satisfies $q=y(z)+w$ and $y(z)+K(p)+(p-c)y'(z)=0$. At the government optimum $S=\Gamma$. The theorem states an optimality result, while the program above allows $S>\Gamma$.

For the ten numerical cases take $y(z)=d-bz$, $\epsilon\sim U[-a,a]$, $c,b>0$, $0<3a<bc$ and $a<m=d-bc<\Gamma$. Nonnegative demand gives $p\le r+(d-a)/b$. All nonnegative posted prices including $p\le c$ are compared, and admitting negative prices gives the same optimum. Put $x=d-b(p-r)$. Exact evaluation uses $S=x+H(q-x)$, where $H(t)=t$ for $t\le-a$, $H(t)=-(a-t)^2/(4a)$ for $-a<t<a$, and $H(t)=0$ for $t\ge a$. Report a subsidy and its producer response. Compare all admissible price and production choices, including the boundaries, when establishing the minimum expected public payment.
