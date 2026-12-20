# Multistage Distribution Operation and Storage Planning under Component Failures

Choose battery apparent-power capacities once, and a nonanticipative operating plan for every eligible history of single-line or single-generator failures on a radial distribution network. A component remains unavailable during its recovery interval. Another disruption may occur only after recovery. Each continuation receives its parent's active generation, stored energy and installed capacities.

The radial network has bus, physical-line, generator and battery sets $\mathcal N,\mathcal E,\mathcal G,\mathcal B$. The equipment at bus $i$ is $\mathcal G_i,\mathcal B_i$. Periods are $\mathcal T=\{1,\ldots,T\}$ for positive integer $T$. Every $\omega\in\Omega$ specifies one failed line or generator. $\mathcal L_b$ contains every affine efficiency piece of battery $b$.

Fixed data comprise demand $d_{it}^p,d_{it}^q$; resistance, reactance and line rating $R_{ij},X_{ij},W_{ij}$; squared-voltage bounds $\underline V_i,\bar V_i$; generator bounds $\underline s_g^p,\bar s_g^p,\underline s_g^q,\bar s_g^q$ and ramp bounds $R_g^D,R_g^U$; energy bound $\bar I_b$, apparent-capacity bound $\bar u_b$, initial inventory $w_b^{\mathrm{initial}}$, efficiency coefficients $\alpha_b^\ell,\beta_b^\ell$ and positive period length $\Delta_t$; investment cost $c_b^B$, linear/quadratic generation coefficients $c_{g,1},c_{g,2}$ and mismatch coefficient $c^l$; recovery $\tau^\omega$, probabilities and finite relaxation coefficient $M$. Bounds may differ by equipment and recovery is a nonnegative integer. Neither $c^l$ nor $M$ receives an additional positivity or sufficient-relaxation-bound condition.

Continuous decisions $s^p,s^q$ are generation, $P,Q$ signed line flows, $V$ squared voltage, $w$ stored energy, $y$ pre-loss active battery output, and $z^p,z^q$ actual battery output. The capacity decision $u$ purchases apparent power, not stored energy. The four mismatch components $L^{p+},L^{p-},L^{q+},L^{q-}$ are nonnegative. Domains are those shown below; no extra sign restriction is imposed on $P,Q,y,z^p,z^q$. Hats denote fixed entering states in a continuation; a dot collects the corresponding equipment components. Every history has complete operating variables from its start through $T$, although its plan is implemented only before the next disruption.

Waiting duration $d\in\{1,\ldots,T\}$ and next scenario are independent: $p_d^\omega=p_d p^\omega$. Each marginal is nonnegative and sums to one. Relative to the time from which waiting begins, its distribution does not additionally depend on earlier history. Conditional on the entering state, future value is independent of earlier disruptions and decisions. The fixed indicators $B_{ijt}^\omega,B_{gt}^\omega$ equal one only for the selected failed component during $t_D,\ldots,t_D+\tau^\omega$, including both endpoints and restricting attention to in-horizon periods; all others are zero. Zero recovery still disables the component in its start period.

The data satisfy $\underline s_g^p=0$, $c_{g,2}\ge0$, and at least one $\beta_b^\ell=0$ for every battery. All affine efficiency inequalities hold simultaneously as the hypograph relaxation, without piece selection or equality to the curve. Entering generation, energy and capacity lie respectively in the original generator interval, $[0,\bar I_b]$ and $[0,\bar u_b]$, without multiplying incoming bounds by the new outage availability. Costs and ramps receive no extra $\Delta_t$ factor.

Let $C$ denote the operating cost over each implemented interval.

## Nominal operation
$$
\begin{aligned}
z^*=\min\ &\sum_{b\in\mathcal B}c_b^B u_b+\sum_{t=1}^{T}\sum_{\omega\in\Omega}p_t^\omega\Bigl[C_{1,t}(s^p,L^{p+},L^{p-},L^{q+},L^{q-})\\
&\hspace{43mm}+f_{1+t}^\omega(s_{\cdot t}^p,w_{\cdot t},u)\Bigr].
\end{aligned}\tag{1a}
$$
Subject to
$$
\begin{aligned}
\sum_{b\in\mathcal B_i}z_{bt}^p+\sum_{g\in\mathcal G_i}s_{gt}^p-d_{it}^p+L_{it}^{p+}-L_{it}^{p-}&=\sum_{ij\in\mathcal E}P_{ijt} &&\forall i\in\mathcal N,\ t\in\mathcal T,
\end{aligned}\tag{1b}
$$

$$
\begin{aligned}
\sum_{b\in\mathcal B_i}z_{bt}^q+\sum_{g\in\mathcal G_i}s_{gt}^q-d_{it}^q+L_{it}^{q+}-L_{it}^{q-}&=\sum_{ij\in\mathcal E}Q_{ijt} &&\forall i\in\mathcal N,\ t\in\mathcal T,
\end{aligned}\tag{1c}
$$

$$
\begin{aligned}
(P_{ijt})^2+(Q_{ijt})^2&\leq W_{ij}^2 &&\forall ij\in\mathcal E,\ t\in\mathcal T,
\end{aligned}\tag{1d}
$$

$$
\begin{aligned}
V_{jt}&=V_{it}-2(R_{ij}P_{ijt}+X_{ij}Q_{ijt}) &&\forall ij\in\mathcal E,\ t\in\mathcal T,
\end{aligned}\tag{1e}
$$

$$
\begin{aligned}
R_g^D\leq s_{gt}^p-s_{g,t-1}^p&\leq R_g^U &&\forall g\in\mathcal G,\ t=2,\ldots,T,
\end{aligned}\tag{1f}
$$

$$
\begin{aligned}
\underline{s}_g^p\leq s_{gt}^p&\leq\bar{s}_g^p &&\forall g\in\mathcal G,\ t\in\mathcal T,
\end{aligned}\tag{1g}
$$

$$
\begin{aligned}
\underline{s}_g^q\leq s_{gt}^q&\leq\bar{s}_g^q &&\forall g\in\mathcal G,\ t\in\mathcal T,
\end{aligned}\tag{1h}
$$

$$
\begin{aligned}
\underline V_i\leq V_{it}&\leq\bar V_i &&\forall i\in\mathcal N,\ t\in\mathcal T,
\end{aligned}\tag{1i}
$$

$$
\begin{aligned}
w_{bt}&=w_{b,t-1}-y_{bt}\Delta_t &&\forall b\in\mathcal B,\ t\in\mathcal T,
\end{aligned}\tag{1j}
$$

$$
\begin{aligned}
(z_{bt}^p)^2+(z_{bt}^q)^2&\leq u_b^2 &&\forall b\in\mathcal B,\ t\in\mathcal T,
\end{aligned}\tag{1k}
$$

$$
\begin{aligned}
z_{bt}^p&\leq\alpha_b^\ell y_{bt}+\beta_b^\ell &&\forall b\in\mathcal B,\ \ell\in\mathcal L_b,\ t\in\mathcal T,
\end{aligned}\tag{1l}
$$

$$
\begin{aligned}
0\leq w_{bt}&\leq\bar I_b &&\forall b\in\mathcal B,\ t\in\mathcal T,
\end{aligned}\tag{1m}
$$

$$
\begin{aligned}
0\leq u_b&\leq\bar u_b &&\forall b\in\mathcal B,
\end{aligned}\tag{1n}
$$

$$
\begin{aligned}
L_{it}^{p+},L_{it}^{p-},L_{it}^{q+},L_{it}^{q-}&\geq0 &&\forall i\in\mathcal N,\ t\in\mathcal T.
\end{aligned}\tag{1o}
$$

## Operation after an outage
Given an observed disruption $\bar\omega$ at time $t_D$, write
$j_d=t_D+\tau^{\bar\omega}+d$.
$$
\begin{aligned}
f_{t_D}^{\bar\omega}(\hat s,\hat w,\hat u)=\min\
\sum_{d=1}^{T}\sum_{\omega'\in\Omega}p_d p^{\omega'}
\bigl[C_{t_D,\min(j_d-1,T)}+\mathcal F_{j_d}^{\omega'}\bigr],\\
\mathcal F_{j}^{\omega'}=
\begin{cases}f_j^{\omega'}(s_{\cdot,j-1}^p,w_{\cdot,j-1},u),&j\leq T,\\
0,&j>T.\end{cases}
\end{aligned}\tag{2a}
$$
No out-of-horizon state variable is read. In the following conditional
constraints, $\omega=\bar\omega$ denotes the observed scenario.
Subject to
$$
\begin{aligned}
\sum_{b\in\mathcal B_i}z_{bt}^p+\sum_{g\in\mathcal G_i}s_{gt}^p-d_{it}^p+L_{it}^{p+}-L_{it}^{p-}&=\sum_{ij\in\mathcal E}P_{ijt} &&\forall i\in\mathcal N,\ t=t_D,\ldots,T,
\end{aligned}\tag{2b}
$$

$$
\begin{aligned}
\sum_{b\in\mathcal B_i}z_{bt}^q+\sum_{g\in\mathcal G_i}s_{gt}^q-d_{it}^q+L_{it}^{q+}-L_{it}^{q-}&=\sum_{ij\in\mathcal E}Q_{ijt} &&\forall i\in\mathcal N,\ t=t_D,\ldots,T,
\end{aligned}\tag{2c}
$$

$$
\begin{aligned}
(P_{ijt})^2+(Q_{ijt})^2&\leq(1-B_{ijt}^{\omega})W_{ij}^2 &&\forall ij\in\mathcal E,\ t=t_D,\ldots,T,
\end{aligned}\tag{2d}
$$

$$
\begin{aligned}
V_{jt}-V_{it}&\leq-2(R_{ij}P_{ijt}+X_{ij}Q_{ijt})+B_{ijt}^{\omega}M &&\forall ij\in\mathcal E,\ t=t_D,\ldots,T,
\end{aligned}\tag{2e}
$$

$$
\begin{aligned}
V_{jt}-V_{it}&\geq-2(R_{ij}P_{ijt}+X_{ij}Q_{ijt})-B_{ijt}^{\omega}M &&\forall ij\in\mathcal E,\ t=t_D,\ldots,T,
\end{aligned}\tag{2f}
$$

$$
\begin{aligned}
s_{gt}^p-s_{g,t-1}^p&\geq R_g^D-B_{gt}^{\omega}M &&\forall g\in\mathcal G,\ t=t_D,\ldots,T,
\end{aligned}\tag{2g}
$$

$$
\begin{aligned}
s_{gt}^p-s_{g,t-1}^p&\leq R_g^U+B_{gt}^{\omega}M &&\forall g\in\mathcal G,\ t=t_D,\ldots,T,
\end{aligned}\tag{2h}
$$

$$
\begin{aligned}
\underline{s}_g^p(1-B_{gt}^{\omega})\leq s_{gt}^p&\leq\bar{s}_g^p(1-B_{gt}^{\omega}) &&\forall g\in\mathcal G,\ t=t_D,\ldots,T,
\end{aligned}\tag{2i}
$$

$$
\begin{aligned}
\underline{s}_g^q(1-B_{gt}^{\omega})\leq s_{gt}^q&\leq\bar{s}_g^q(1-B_{gt}^{\omega}) &&\forall g\in\mathcal G,\ t=t_D,\ldots,T,
\end{aligned}\tag{2j}
$$

$$
\begin{aligned}
\underline V_i\leq V_{it}&\leq\bar V_i &&\forall i\in\mathcal N,\ t=t_D,\ldots,T,
\end{aligned}\tag{2k}
$$

$$
\begin{aligned}
w_{bt}&=w_{b,t-1}-y_{bt}\Delta_t &&\forall b\in\mathcal B,\ t=t_D,\ldots,T,
\end{aligned}\tag{2l}
$$

$$
\begin{aligned}
(z_{bt}^p)^2+(z_{bt}^q)^2&\leq u_b^2 &&\forall b\in\mathcal B,\ t=t_D,\ldots,T,
\end{aligned}\tag{2m}
$$

$$
\begin{aligned}
z_{bt}^p&\leq\alpha_b^\ell y_{bt}+\beta_b^\ell &&\forall b\in\mathcal B,\ \ell\in\mathcal L_b,\ t=t_D,\ldots,T,
\end{aligned}\tag{2n}
$$

$$
\begin{aligned}
0\leq w_{bt}&\leq\bar I_b &&\forall b\in\mathcal B,\ t=t_D,\ldots,T,
\end{aligned}\tag{2o}
$$

$$
\begin{aligned}
0\leq u_b&\leq\bar u_b &&\forall b\in\mathcal B,
\end{aligned}\tag{2p}
$$

$$
\begin{aligned}
L_{it}^{p+},L_{it}^{p-},L_{it}^{q+},L_{it}^{q-}&\geq0 &&\forall i\in\mathcal N,\ t=t_D,\ldots,T,
\end{aligned}\tag{2q}
$$

$$
\begin{aligned}
s_{g,t_D-1}^p&=\hat s_{g,t_D-1}^p &&\forall g\in\mathcal G,
\end{aligned}\tag{2r}
$$

$$
\begin{aligned}
w_{b,t_D-1}&=\hat w_{b,t_D-1} &&\forall b\in\mathcal B,
\end{aligned}\tag{2s}
$$

$$
\begin{aligned}
u_b&=\hat u_b &&\forall b\in\mathcal B.
\end{aligned}\tag{2t}
$$

## Recursion and state conventions
Constraints apply to every eligible history, including those of probability zero. Continuation cost is zero when $1+t>T$. The initial energy satisfies

$$
w_{b0}=w_b^{\mathrm{initial}},\qquad 0\leq w_b^{\mathrm{initial}}\leq\bar I_b.
$$

Each physical edge has one stored orientation. In nodal sums,
$\sum_{ij\in\mathcal E}P_{ijt}$ means outgoing stored flows minus incoming
stored flows; likewise for $Q$. Reverse-arc values are the negatives.
Generator limits, storage limits and recovery times may be heterogeneous;
there is no common-voltage-intersection requirement.

$$
\begin{aligned}
C_{t_1,t_2}(s^p,L^{p+},L^{p-},L^{q+},L^{q-})
={}&\sum_{t=t_1}^{\min\{t_2,T\}}\left[\sum_{i\in\mathcal N}c^l\left(L_{it}^{p+}+L_{it}^{p-}+L_{it}^{q+}+L_{it}^{q-}\right)\right.\\
&\left.\hspace{31mm}+\sum_{g\in\mathcal G}\left(c_{g,2}(s_{gt}^p)^2+c_{g,1}s_{gt}^p\right)\right].
\end{aligned}\tag{C}
$$
