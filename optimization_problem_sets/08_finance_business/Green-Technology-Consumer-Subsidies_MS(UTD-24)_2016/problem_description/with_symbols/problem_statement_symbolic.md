# Minimum expected consumer rebate expenditure with a price-setting supplier

Consider one period, one government and one supplier with full information. The inputs are the unit production cost $c$, common adoption target $\Gamma$, nominal demand function $y$ and law of an additive shock $\epsilon$ with CDF $F$. Salvage value and underage penalty satisfy $v=u=0$. Let $r$ be the rebate per purchase, $p$ the posted price and $q$ planned production. The order of events is $r$, then $(p,q)$, then $\epsilon$ and sales. Define

$$z=p-r,\qquad D(z,\epsilon)=y(z)+\epsilon,\qquad S(r,p,q)=\mathbb E_\epsilon[\min\{q,D(z,\epsilon)\}].$$

Demand depends on prices only through $z$. On its applicable domain $y$ is positive, twice differentiable, decreasing and invertible, with $y(c)<\Gamma$. The shock has mean zero. Write $\mathcal A(r)$ for admissible posted prices and production quantities at rebate $r$.

For each announced $r$, the supplier chooses a global best response

$$(p_r,q_r)\in\operatorname*{arg\,max}_{(p,q)\in\mathcal A(r)}\{pS(r,p,q)-cq\}.$$

The government seeks the rebate that minimizes its expected expenditure, with the corresponding supplier response.

$$\mathrm{Exp}^*=\min_{r\ge0}\ rS(r,p_r,q_r)\qquad\text{subject to}\qquad S(r,p_r,q_r)\ge\Gamma.$$
