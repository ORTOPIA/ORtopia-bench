# Preventive security-constrained AC optimal power flow: symbolic statement

Use the disclosed corrected model B: contingency mean, endpoint-voltage definition, operative equation (7), squared active self terms, online-equipment domains and frequency-drop convention. These are disclosed corrections, not a literal source-transcription claim.

Let $\mathcal N,\mathcal G,\mathcal E$ denote buses, generators and AC lines. $\mathcal K$ is any finite nonempty contingency set excluding $0$, and $\mathcal K_0=\{0\}\cup\mathcal K$. Online subsets satisfy $\mathcal G(0)=\mathcal G$ and $\mathcal E(0)=\mathcal E$. The fixed endpoint/connection maps are $n(g),o(e),d(e)$, and $n^{\rm ref}\in\mathcal N$ is the reference bus. Transformers, phase shifters and DC lines are excluded from this selected model.

Voltage magnitudes/angles, generator and terminal powers, continuous shunt susceptances and controller deviations are real decisions. Nodal imbalance slacks $\sigma^P,\sigma^Q$ are signed; terminal overload slacks and all complementarity auxiliaries are nonnegative. $\nu^{\pm}_{n(g),k}$ is shared by generators at the same bus. $\delta_k$ is base frequency minus post-contingency frequency. No extra finite angle/frequency limits, discrete shunt steps or cross-state shunt equalities apply.

Fixed voltage envelopes and electrical parameters satisfy
$$
\underline V_n^E\le\underline V_n\le\overline V_n\le\overline V_n^E,\quad A_g\ge0,\quad 0<R_e\le R_e^E.
$$
Terminal voltages are definitions, not independent variables:
$$
v_{e,o,k}:=v_{o(e),k},\qquad v_{e,d,k}:=v_{d(e),k}.
$$
$P_n^L,Q_n^L$ are fixed loads. $C_g$ is a supplied generation cost, $C_e$ is convex increasing on nonnegative overload, and $C_n^P,C_n^Q$ are convex, nonlinear and symmetric about zero. Cost functions are supplied inputs; a synthetic polynomial data choice does not limit the general function classes.

Minimize:

$$
\sum_{g\in\mathcal G}C_g(p_{g,0})+\sum_{e\in\mathcal E}\bigl(C_e(\sigma_{e,o,0})+C_e(\sigma_{e,d,0})\bigr)+\sum_{n\in\mathcal N}\bigl(C_n^P(\sigma_{n,0}^P)+C_n^Q(\sigma_{n,0}^Q)\bigr)+\frac{1}{|\mathcal K|}\sum_{k\in\mathcal K}\left(\sum_{e\in\mathcal E(k)}\bigl(C_e(\sigma_{e,o,k})+C_e(\sigma_{e,d,k})\bigr)+\sum_{n\in\mathcal N}\bigl(C_n^P(\sigma_{n,k}^P)+C_n^Q(\sigma_{n,k}^Q)\bigr)\right)
$$

Satisfy every row below for all stated indices. Base and all contingency states are retained; no singleton restriction applies.

**Normal and emergency voltage bounds (4)-(5)**

$$
\underline V_n\leq v_{n,0}\leq\overline V_n;\quad\underline V_n^E\leq v_{n,k}\leq\overline V_n^E
$$

For every $n\in\mathcal N$, use the base interval in state zero and the second interval for every $k\in\mathcal K$.

**Generator-output bounds (6)**

$$
\underline P_g\leq p_{g,k}\leq\overline P_g,\quad\underline Q_g\leq q_{g,k}\leq\overline Q_g
$$

$g\in\mathcal G(k),k\in\mathcal K_0$. Online generators only; outaged generators use (13).

**Voltage-controller connection (7)**

$$
\nu_{n(g),k}^{+}-\nu_{n(g),k}^{-}=v_{n(g),k}-v_{n(g),0}
$$

$g\in\mathcal G(k),k\in\mathcal K$. This voltage connection is part of the operative transition block in formulation B.

**Reactive upper-limit complementarity (8)**

$$
0\leq\nu_{n(g),k}^{-}\perp\overline Q_g-q_{g,k}\geq0
$$

$g\in\mathcal G(k),k\in\mathcal K$. Retain both nonnegative factors and exact zero product.

**Reactive lower-limit complementarity (9)**

$$
0\leq\nu_{n(g),k}^{+}\perp q_{g,k}-\underline Q_g\geq0
$$

$g\in\mathcal G(k),k\in\mathcal K$. Retain both nonnegative factors and exact zero product; (7) is operative.

**Active frequency-drop response (10)**

$$
\rho_{g,k}^{+}-\rho_{g,k}^{-}=p_{g,k}-(p_{g,0}+A_g\delta_k)
$$

$g\in\mathcal G(k),k\in\mathcal K$. Plus sign with delta defined as frequency drop, positive for frequency decrease.

**Active upper-limit complementarity (11)**

$$
0\leq\rho_{g,k}^{-}\perp\overline P_g-p_{g,k}\geq0
$$

$g\in\mathcal G(k),k\in\mathcal K$. Retain nonnegativity and exact zero product.

**Active lower-limit complementarity (12)**

$$
0\leq\rho_{g,k}^{+}\perp p_{g,k}-\underline P_g\geq0
$$

$g\in\mathcal G(k),k\in\mathcal K$. Retain nonnegativity and exact zero product.

**Outaged-generator zero injections (13)**

$$
p_{g,k}=q_{g,k}=0
$$

$g\in\mathcal G\setminus\mathcal G(k),k\in\mathcal K$. Outaged generator active/reactive output is zero; online bounds (6) do not apply to it.

**Shunt bounds (14)**

$$
\underline B_n\leq b_{n,k}\leq\overline B_n
$$

$n\in\mathcal N,k\in\mathcal K_0$. Condition-indexed continuous bounds.

**Polar line flows (15)-(18)**

$$
p_{e,o,k}=G_ev_{o(e),k}^{2}-G_e\cos(\theta_{o(e),k}-\theta_{d(e),k})v_{o(e),k}v_{d(e),k}-B_e\sin(\theta_{o(e),k}-\theta_{d(e),k})v_{o(e),k}v_{d(e),k}
$$

$$
q_{e,o,k}=-(B_e+B_e^{CH}/2)v_{o(e),k}^{2}+B_e\cos(\theta_{o(e),k}-\theta_{d(e),k})v_{o(e),k}v_{d(e),k}-G_e\sin(\theta_{o(e),k}-\theta_{d(e),k})v_{o(e),k}v_{d(e),k}
$$

$$
p_{e,d,k}=G_ev_{d(e),k}^{2}-G_e\cos(\theta_{d(e),k}-\theta_{o(e),k})v_{d(e),k}v_{o(e),k}-B_e\sin(\theta_{d(e),k}-\theta_{o(e),k})v_{d(e),k}v_{o(e),k}
$$

$$
q_{e,d,k}=-(B_e+B_e^{CH}/2)v_{d(e),k}^{2}+B_e\cos(\theta_{d(e),k}-\theta_{o(e),k})v_{d(e),k}v_{o(e),k}-G_e\sin(\theta_{d(e),k}-\theta_{o(e),k})v_{d(e),k}v_{o(e),k}
$$

$e\in\mathcal E(k),k\in\mathcal K_0$. Squared self-voltage active terms apply only to online lines.

**Outaged-line flow zeroing (19)**

$$
p_{e,o,k}=p_{e,d,k}=q_{e,o,k}=q_{e,d,k}=0
$$

$e\in\mathcal E\setminus\mathcal E(k),k\in\mathcal K$. Only zero-flow equations apply to outaged lines; active-line equations are not imposed there.

**Normal terminal current ratings (20)**

$$
\sqrt{p_{e,o,0}^{2}+q_{e,o,0}^{2}}\leq R_ev_{e,o,0}+\sigma_{e,o,0};\quad\sqrt{p_{e,d,0}^{2}+q_{e,d,0}^{2}}\leq R_ev_{e,d,0}+\sigma_{e,d,0}
$$

$e\in\mathcal E$. Endpoint voltages are explicitly the corresponding bus magnitudes; two separate nonnegative terminal slacks; use exact norm inequalities.

**Emergency terminal current ratings (21)**

$$
\sqrt{p_{e,o,k}^{2}+q_{e,o,k}^{2}}\leq R_e^Ev_{e,o,k}+\sigma_{e,o,k};\quad\sqrt{p_{e,d,k}^{2}+q_{e,d,k}^{2}}\leq R_e^Ev_{e,d,k}+\sigma_{e,d,k}
$$

$e\in\mathcal E(k),k\in\mathcal K$. Endpoint voltages are explicitly the corresponding bus magnitudes; two separate nonnegative terminal slacks; use exact norm inequalities.

**Overload-slack domains**

$$
\sigma_{e,o,k}\geq0,\quad\sigma_{e,d,k}\geq0
$$

$e\in\mathcal E,k=0; e\in\mathcal E(k),k\in\mathcal K$. Nonnegative only at indices in the corresponding rating families; no outaged-contingency-line slack is allocated.

**Active nodal balance (22)**

$$
\sum_{g\in\mathcal G(k):n(g)=n}p_{g,k}-P_n^L-\sum_{e\in\mathcal E(k):o(e)=n}p_{e,o,k}-\sum_{e\in\mathcal E(k):d(e)=n}p_{e,d,k}=\sigma_{n,k}^P
$$

$n\in\mathcal N,k\in\mathcal K_0$. Signed residual; only online equipment appears in the sums.

**Reactive nodal balance (23)**

$$
\sum_{g\in\mathcal G(k):n(g)=n}q_{g,k}-Q_n^L+b_{n,k}v_{n,k}^{2}-\sum_{e\in\mathcal E(k):o(e)=n}q_{e,o,k}-\sum_{e\in\mathcal E(k):d(e)=n}q_{e,d,k}=\sigma_{n,k}^Q
$$

$n\in\mathcal N,k\in\mathcal K_0$. Signed residual with the printed positive shunt term.

**Reference angle**

$$
\theta_{n^{\mathrm{ref}},k}=0
$$

$k\in\mathcal K_0$. Source-stated angle convention in every system condition.
