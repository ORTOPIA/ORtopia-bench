# What should the retailer charge and how much stock should it receive?

A retailer sets prices and replenishment quantities over $T$ periods. The initial net inventory $x_1$, fixed ordering cost $k>0$, unit purchase cost $c>0$ and end-of-period cost function $h$ are known. The demand curve $D_0$ and noise distribution $\mu_0$ are initially unknown.

The price satisfies $p_t\in[0,1]$. The continuous decreasing mean demand curve $D_0$ has $D_0(0)=\bar d_0$ and $D_0(1)=\underline d_0$. Realized demand is $d_t=D_0(p_t)+\beta_t$, with a shock $\beta_t$ of zero-mean continuous law $\mu_0$ and density satisfying $\|f_{\mu_0}\|_\infty<A<\infty$. At every allowed price $0<\underline d\le d_t\le\bar d$ almost surely.

Demand has the form $D_0(p)=\mathfrak D(\eta(p)\mid\theta_0)$ with a known feature map $\eta$ and family and an unknown parameter $\theta_0$. For all prices $p,p^\prime$ a given finite constant $L$ satisfies $\|\eta(p)\|_2\le L$, $\|\eta(p)-\eta(p^\prime)\|_2\le L|p-p^\prime|$ and $|D_0(p)-D_0(p^\prime)|\le L^2|p-p^\prime|$.

After observing opening net inventory $x_t$, the retailer chooses $p_t$ and an inventory target $y_t\ge x_t$. The policy $\pi$ may use only initial inventory and past prices, targets and demands. The order $y_t-x_t$ arrives immediately, before $d_t$ is observed. The next opening balance is $x_{t+1}=y_t-d_t$, with backlogs carried as negative inventory.

The closing charge $h$ is nonnegative and convex, with $|h(x)-h(x^\prime)|\le L^\prime|x-x^\prime|$ for $L^\prime\ge1$. Profit is $\mathfrak r_t=p_td_t-c(y_t-x_t)-k\mathbf1\{y_t>x_t\}-h(x_{t+1})$. All charges apply in the final period and there is no salvage payment. The retailer maximizes average expected profit $R_T(\pi)=T^{-1}\sum_{t=1}^T\mathbb E[\mathfrak r_t]$.

## Decisions and evaluation by instance

The small and medium instances use linear mean demand, independent uniform shocks and a closing cost equal to a base fee plus a charge on absolute net inventory. The policy specifies a single price, a regular inventory target and a final-period target. Use the regular target until the last period, then use the final target. Each target must cover every possible opening inventory. An order of zero incurs no fixed fee. The evaluator averages expected profits over the entire horizon, integrating over the uniform shocks. At price $p$, mean demand is $m=u+b(1-p)$, shocks are uniform on $[-w,w]$ and closing cost is $h_0+\ell |x_{t+1}|$. The regular target $s$ and the final target $z$ must satisfy $s\ge x_1$ and $z\ge s-m+w$.

The large instance uses a quadratic demand curve and mixture noise. Targets, prices and the threshold are integer multiples of 1/1024. Both targets must exceed the initial stock. Their absolute difference must be less than the cycle length times the public lower bound on demand per period. Choose a cycle length of one to eight periods, two inventory targets, a price schedule for each state and a demand threshold. Start in state zero and replenish only at cycle starts. The last demand in each cycle determines the next state, which is one exactly when demand exceeds the threshold. The final cycle ends at the horizon. The score is the certified lower bound on expected average profit.

For the empirical instance, specify prices and targets by period. After the first period, actions may also depend on which interval contains the previous demand. A demand at a cutoff belongs to the interval on its right.
