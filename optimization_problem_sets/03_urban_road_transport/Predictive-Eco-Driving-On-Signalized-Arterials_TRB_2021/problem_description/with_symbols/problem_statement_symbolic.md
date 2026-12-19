# Selected relaxed SDP for one MPC update

**Indices and inputs.** Let $T=k+PH(k)$, $J=\{k,\ldots,T\}$, and $J_r=\{t\in J:t_{r,a}(k)\le t\le t_{r,b}(k)\}$. The observation, horizon, step length $\Delta t$, headway $\tau=\tau^{\min}$, jam spacing $s^{jam}$, red endpoints, acceleration bounds and speed limit are data. Write $z=(l_0,v_0,l_c,v_c)^\top$. Its first pair describes the immediately preceding vehicle (IPV). The reference selector uses the last pair, whose printed coordinate labels are $c$.

The joint ambiguity set (47) consists of laws satisfying $\Pr(z\in S)=1$, $(\mathbb Ez-\mu)^\top\Sigma^{-1}(\mathbb Ez-\mu)\le\gamma_3$, and $\mathbb E[(z-\mu)(z-\mu)^\top]\preceq\gamma_4\Sigma$. The source takes $S$ closed and convex, $\gamma_3\ge0$ and $\gamma_4\ge1$. The frozen inputs use $S=\mathbb R^4$ and one static joint population per update. For atoms $a_i$ with weights $w_i$, set $\pi_i=w_i/\sum_h w_h$, $m=\sum_i\pi_i a_i$, and $V=\sum_i\pi_i(a_i-m)(a_i-m)^\top$. Apply this rule to the joint atoms for $(\mu,\Sigma)$ and separately at each stage to the raw and headway IPV populations for $(m_t,V_{1t})$ and $(m_t,V_{2t})$. Their stage means agree. The safety confidence levels satisfy $0<\gamma_1,\gamma_2<1$.

**Correction of (69).** Put $E=[I_2\;0]$, $F=[0\;I_2]$, $Q_p=\left[\begin{smallmatrix}1&\tau\\0&1\end{smallmatrix}\right]$, $C=E^\top Q_p+F^\top=\left[\begin{smallmatrix}Q_p\\I_2\end{smallmatrix}\right]$, $L=Q_p^\top Q_p+I_2$, and $R=I_1$. Expanding $\|Ez-Q_px\|^2+\|Fz-x\|^2$ gives $z^\top I_4 z-2z^\top Cx+x^\top Lx$. Printed (66) and (69) multiply the $4\times4$ Gram coefficient by a two-component state. The expansion fixes the $4\times2$ mixed coefficient and gives $+Cx$ in the epigraph column. Equation (23) ends reference tracking at $T-1$. Equation (40) and the blocks in (68)–(69) support the selected use of both residuals through $T$.

**Decisions and objective (68).** Use $x_t=(l_t,v_t)^\top\in\mathbb R^2$ through $T+1$. For every $t\in J$, take $u_t,r_t,s_{d,t}\in\mathbb R$, $p_t,q_t\in\mathbb R^4$, $Q_t,P_t\in\mathbb S^4$, $X_t\in\mathbb S^2$, and $U_t\in\mathbb S^1$, where $\mathbb S^h$ denotes real symmetric matrices. Here $Q,P,p,q,r$ abbreviate the corresponding subscript-$d$ variables. With $D\bullet H=\operatorname{tr}(D^\top H)$, minimize

$$\sum_{t\in J}\big[(\gamma_4\Sigma-\mu\mu^\top)\bullet Q_t+r_t+\Sigma\bullet P_t-2\mu^\top p_t+\gamma_3s_{d,t}\big].$$

**Moment and epigraph rows (69)–(70).** For every $t\in J$, impose $q_t=-p_t-Q_t\mu$ and define $b_t=q_t/2+Cx_t$. Require

$$\begin{bmatrix}Q_t-I_4&b_t\\ b_t^\top&r_t-L\bullet X_t-R\bullet U_t\end{bmatrix}\succeq0,\qquad \begin{bmatrix}P_t&p_t\\p_t^\top&s_{d,t}\end{bmatrix}\succeq0,\qquad Q_t\succeq0,\quad r_t\ge0,\quad X_t\succeq0,\quad U_t\succeq0.$$

The unindexed $r_d$ printed in the first block is the stage epigraph $r_t$. The objective retains the negative mean term and the coefficients of (68), which differ from (65). The column retains the half factor of (69), which differs from (64). The final relaxation leaves $X_t,U_t$ independently PSD. It imposes neither ranks nor equalities or Schur blocks linking the lifts to $x_t,u_t$.

**Safety rows (71)–(72).** Write $m_{l,t}=(m_t)_1$ and $h_{it}=\sqrt{\gamma_i(V_{it})_{11}/(1-\gamma_i)}$. The two scalar rows are

$$l_t+h_{1t}\le m_{l,t}-s^{jam}\quad(t\in J_r),\qquad l_t+\tau v_t+h_{2t}\le m_{l,t}-s^{jam}\quad(t\in J).$$

These use $K_r=(1,0)$, $K_s=(1,\tau)$ and $G_r=G_s=(-1,0)$. The one-sided Chebyshev theorem cited for these deterministic rows assumes fixed moments. Equivalence over the larger moment-bound sets needs a premise the source does not establish.

**Physical rows (73)–(78).** With $A=\left[\begin{smallmatrix}1&\Delta t\\0&1\end{smallmatrix}\right]$ and $B=((\Delta t)^2/2,\Delta t)^\top$, impose $x_k=x^{obs}(k)$ and $x_{t+1}=Ax_t+Bu_t$ for all $t\in J$. For each such $t$, (75) and (77) each impose $u^{\min}\le u_t\le u^{\max}$, and (76) and (78) each impose $v_t\le v^{limit}$. Speed is bounded only above. The last dynamics row produces $x_{T+1}$, while the cost and stage inequalities end at $T$.

The model is the labeled reconstruction of Zhao and Zhang, *Transportation Research Part B* 145 (2021), §4.2.4, printed p. 103, DOI 10.1016/j.trb.2020.12.009. The supplied certificates concern ten frozen single updates of this reconstruction.
