# Joint pricing and replenishment

## Decisions and inventory

Given initial net inventory $x_1$, choose $p_t\in[0,1]$ and $y_t\ge x_t$ from past prices, targets and realized demands. The order $y_t-x_t$ arrives before demand $d_t=D_0(p_t)+\beta_t$. Carry forward $x_{t+1}=y_t-d_t$, including negative balances.

## Profit

Maximize the finite-horizon average

$$
\frac{1}{T}\sum_{t=1}^T\mathbb E\left[p_td_t-c(y_t-x_t)-k\mathbf1\{y_t>x_t\}-h(x_{t+1})\right].
$$

There is no salvage value. In the small and medium instances the evaluation environment uses $D_0(p)=u+b(1-p)$, $\beta_t\sim U[-w,w]$ and $h(x)=h_0+\ell|x|$. In the large instance the mean is $a-bp-ep^2$. Its cycle length $L$ and the two targets $z_0,z_1$ must satisfy $\min(z_0,z_1)>x_1$ and $|z_0-z_1|<L\underline d$, where $\underline d$ is the public lower demand bound. Targets, prices and the threshold are given in units of $1/1024$.

## Decisions and evaluation by instance

The small and medium instances use linear mean demand, independent uniform shocks and a closing cost equal to a base fee plus a charge on absolute net inventory. The policy specifies a single price, a regular inventory target and a final-period target. Use the regular target until the last period, then use the final target. Each target must cover every possible opening inventory. An order of zero incurs no fixed fee. The evaluator averages expected profits over the entire horizon, integrating over the uniform shocks. At price $p$, mean demand is $m=u+b(1-p)$, shocks are uniform on $[-w,w]$ and closing cost is $h_0+\ell |x_{t+1}|$. The regular target $s$ and the final target $z$ must satisfy $s\ge x_1$ and $z\ge s-m+w$.

The large instance uses a quadratic demand curve and mixture noise. Choose a cycle length of one to eight periods, two inventory targets, a price schedule for each state and a demand threshold. Start in state zero and replenish only at cycle starts. The last demand in each cycle determines the next state, which is one exactly when demand exceeds the threshold. The final cycle ends at the horizon. The score is the certified lower bound on expected average profit.

For the empirical instance, specify prices and targets by period. After the first period, actions may also depend on which interval contains the previous demand. A demand at a cutoff belongs to the interval on its right.
