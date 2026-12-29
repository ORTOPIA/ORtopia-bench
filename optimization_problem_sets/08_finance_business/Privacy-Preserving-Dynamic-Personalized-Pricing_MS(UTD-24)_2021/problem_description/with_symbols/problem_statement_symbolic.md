# Dynamic personalized pricing with private demand information

## Customers, prices and demand

A retailer has unlimited stock of one product. Customer contexts $x_{1:T}$ are fixed in advance. At time $t$, the retailer observes $x_t$, quotes $p_t\in[0,1]$ and then observes a purchase $y_t\in\{0,1\}$. Let $\mathcal F_t$ be the history of completed transactions, $\phi_t=\phi(x_t,p_t)$ and $\|\phi(x,p)\|_2\le1$. The demand parameter $\|\theta^*\|_2\le1$ is unavailable to the pricing rule. The three instances use Bernoulli demand with a logistic mean.

$$
f(z)=\frac{1}{1+\exp(-z)},\qquad \Pr(y_t=1\mid x_t,p_t,\mathcal F_{t-1})=f(\phi_t^\top\theta^*).
$$

Demand minus its conditional mean has conditional expectation zero. Expected revenue is $V=\mathbb E[\sum_{t=1}^T p_ty_t]$. The small and medium tasks minimize expected regret under a prescribed pricing rule. The large task maximizes a guaranteed lower bound on the expected revenue of that rule.

## Information available for a quote

During periods $1,\ldots,T_0$, prices are independent uniform draws on $[0,1]$. Subsequent quotes use only current context and private summaries through $t-1$. One binary partition covers the horizon. Write $\mathcal B(j)$ for the aligned dyadic blocks partitioning $1,\ldots,j$ in decreasing powers of two from the binary expansion of $j$. A block reused in different prefixes carries the same noise. For $1\le j<T$, the release is

$$
R_j=\sum_{B\in\mathcal B(j)}\left(\sum_{s\in B}\phi_s\phi_s^\top+W_B\right).
$$

The $W_B$ are symmetric with independent centered Gaussian entries across blocks and upper-triangular positions. Write $m=\lceil\log_2 T\rceil$. The covariance and estimation budgets are $(\varepsilon_1,\delta_1)$ and $(\varepsilon_2,\delta_2)$, respectively. Let $D$ be the maximum number of estimates. The base standard deviation and per-fit parameters satisfy

$$
\begin{aligned}
a_1&=\delta_1/(2m),& e_1&=\frac{\varepsilon_1}{2m\ln(1/a_1)},& \sigma&=\frac{\sqrt{2\ln(1.25/a_1)}}{e_1},\\
a_2&=\delta_2/(2D),& e_2&=\frac{\varepsilon_2}{2\sqrt{2D\ln(1/a_2)}},& \nu^2&=\frac{4[8\ln(2/a_2)+4e_2]}{e_2^2}.
\end{aligned}
$$

Initially $(\Lambda,\widehat\theta,c)=(\rho I_d,0,0)$, with $c$ the estimate count. At $t>T_0$, the proposed matrix is $A_t=\rho I_d+R_{t-1}$ in the small and medium instances, with noise standard deviation $\sigma$. The large instance uses $2\sigma$ and $A_t=\rho I_d+\Pi_+(R_{t-1})$, where $\Pi_+$ projects onto positive semidefinite matrices. A new state is required exactly when $c<D$ and $\det A_t>2\det\Lambda$. Otherwise all three quantities are unchanged.

A new state has matrix $A_t$, count $c+1$ and the following estimate using all earlier transactions. For each fit the perturbation $w\sim N(0,\nu^2 I_d)$ is independent and fixed within that fit. The penalty is $r=\max\{\rho,2K/e_2\}$ for logistic derivative bound $K$ on $[-2,2]$.

$$
\widehat\theta=\underset{\|\theta\|_2\le2}{\arg\min}\left\{
\sum_{s<t}\big[\ln(1+\exp(\phi_s^\top\theta))-y_s\phi_s^\top\theta\big]
+\frac r2\|\theta\|_2^2+w^\top\theta\right\}.
$$

The quote must be the largest price attaining the maximum capped score in the applicable state. The feature in the score is evaluated at the candidate price.

$$
\begin{aligned}
S_t(p)&=\min\left\{1,\ p f\big(\phi(x_t,p)^\top\widehat\theta\big)
+\gamma\sqrt{\phi(x_t,p)^\top\Lambda^{-1}\phi(x_t,p)}\right\},\\
p_t&=\max\left(\underset{p\in[0,1]}{\arg\max}\ S_t(p)\right).
\end{aligned}
$$

For databases $D_1,D_2$ differing only in customer $t$'s record $(x_t,y_t)$, the privacy requirement concerns future public quotes. For every measurable set $E$ of future price sequences, with common exploration offers,

$$
\Pr_{D_1}(p_{>t}\in E)\le e^{\varepsilon_1+\varepsilon_2}\Pr_{D_2}(p_{>t}\in E)+\delta_1+\delta_2.
$$

## Small I003 and medium I004

Small I003 has $d=1$, $T=24$, $T_0=4$, $\phi(x_t,p)=(1+x_t)/2$ and $K=2+\exp(2)+\exp(-2)$. Contexts and the true parameter for evaluating demand are given. The submitted offers cover all periods of the first replication, including its registered exploration draws.

The input field `random_seed` determines four independent streams. For replication 1, the exploration stream key is the ASCII string `{random_seed}/explore/1`, with the decimal seed replacing the entire placeholder and no spaces or newline. Its SHA-256 digest, interpreted as an unsigned big-endian integer, is the integer seed for Python’s `random.Random` (MT19937). The first `T0` successive 53-bit uniform values from `random()` are the exploration prices in chronological order. The independent keys for purchases, covariance noise and fit noise replace `explore` with `purchase`, `cov` and `mle`, respectively. These use `random()` for purchase uniforms and `gauss` for centered Gaussian draws at the stated scales.

Medium I004 has $d=10301$, $T=67108871$, $T_0=67108864$ and $K=10$. With zero-based unit vectors $e_j$ and $j=(t-1)\bmod d$, $\phi(x_t,p)=0.8e_j+0.6e_{(j+1)\bmod d}$. The true parameter is a normalized vector of independent standard normal draws from the instance's demand-parameter stream. Specify the exploration stream and each adaptive quote.

The input seed is split into unsigned 32-bit words `lo` and `hi` in low-to-high order. For stream number `s`, the NumPy `SeedSequence` is `[lo, hi, s, 0, 0, 0, 0]`, with generator `PCG64DXSM`. Stream 1 supplies the first `T0` double-precision uniform draws from `Generator.random` in customer order. Stream 2 supplies independent purchase uniforms. The true parameter is the first `d` draws of `Generator.standard_normal` from stream 4, normalized to unit Euclidean length. The exploration stream may be identified by its original seed and length without listing all draws.

Both tasks measure expected regret relative to a seller who knows demand and can choose any price in every period. The expectation covers all sources of randomness, including exploration. A single realized purchase history does not define the objective.

$$
\min\ \mathcal R=\sum_{t=1}^T\max_{p\in[0,1]}p f(\phi(x_t,p)^\top\theta^*)-V.
$$

## Large H001: expected revenue guarantee

Here $T=1012041$, $T_0=4096$, $d=4$, $\rho=400$, $\gamma=1/2$ and $D=15$. A public row contains $(s,k,b,x,y,z,w)$ in order of shift, switch, bias, three attributes and sensitivity. Row notation below is local to one customer. The seven upper price ticks are $P=(88+s,130+s,160+s,185+s,212+s,235+s,256)$, with $P_{-1}=0$. In band $j=0,\ldots,6$, the upper price is $p_j=P_j/256$ and the feature is $v_j/64$. Each band includes its upper endpoint. The first includes zero. With clipping to $[-49,49]$, the numerators are

$$
\begin{aligned}
v_{j1}&=\operatorname{clip}\big(38+b-3j-w\max(0,j-k+1),-49,49\big),\\
v_{j2}&=x+2(j-3),\\
v_{j3}&=y+((j^2+1)\bmod 7)-3,\\
v_{j4}&=z+((2j+1)\bmod 5)-2.
\end{aligned}
$$

Each adaptive period has a nonempty set $J_t$ of retained upper endpoints. Every possible highest-price maximizer must remain in this set. Write $R=\lfloor\sqrt{\rho}\rfloor$. The initial set consists of all seven indices except those $i$ for which some $j>i$ satisfies

$$
2R\cdot 64(P_j-P_i)>9(P_i R+256)\|v_j-v_i\|_2.
$$

For $i=0,\ldots,5$ and $t>T_0$, a decision $h_{it}=0$ makes no further exclusion. A positive $h_{it}$ must be odd and between 5 and 255. It requests exclusion of an initially eligible endpoint and specifies a maximum depth for a binary interval cover of the fitted index in $[-2,2]$. Each exclusion must be valid over the entire ball $\|\widehat\theta\|_2\le2$ and $\Lambda\succeq\rho I_d$, accounting for both the bonus and cap. In each covered region some rival endpoint must beat the excluded score, or tie at a higher price. No exclusion may remove the last eligible endpoint.

For customer $t$ and band $j$, write $p_{tj}=P_{tj}/256$, $p_{t,-1}=0$ and $\mu_{tj}=f(v_{tj}^\top\theta^*/64)$. The simulator holds $\theta^*$ privately. The objective maximizes the following lower bound on expected revenue over all admissible exclusion decisions.

$$
\max_{h}\ L(h)=
\sum_{t=1}^{T_0}\sum_{j=0}^{6}\frac{p_{tj}^2-p_{t,j-1}^2}{2}\,\mu_{tj}
+\sum_{t=T_0+1}^T\min_{j\in J_t(h)}p_{tj}\mu_{tj}.
$$

The first term integrates uniform exploration over each band. The second uses the lowest expected revenue among the retained endpoints for each adaptive customer. Public data support eligibility checks. Numerical revenue evaluation also requires the private demand parameter.
