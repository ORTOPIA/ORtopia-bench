# Robust Portfolio Selection from Paired Historical Information

A portfolio manager uses $N$ historical observations, where $N$ is a positive integer. Each observation's side information $\widehat x_i$ and asset returns $\widehat y_i$ remain paired. Current information is $x_0$, and information dimension $d_x$ and return dimension $d_y$ are positive integers. The allocation vector $\alpha$ belongs to the supplied permissible allocation set $\mathcal A$, and the supporting return level $\beta$ belongs to the supplied permissible range $\mathcal B$.

The transport-radius coefficient $\rho$, conditioning coefficient $\varepsilon$, and return-tradeoff coefficient $\eta$ are given real numbers. The shared transport weight $\lambda_1$ is nonnegative and the shared adjustment $\lambda_2$ can be any real number. Each sample has a nonnegative assessment $\theta_i$ and a nonnegative linking amount $z_i$. The shared proportion satisfies $0\le w\le 1$. The allocation and the sampled return vectors have the same dimension.

The allocation and the shared variables must satisfy $\sqrt{4\|\alpha\|_2^2+(1-w-\varepsilon\lambda_1)^2}\le 1-w+\varepsilon\lambda_1$.

For each sample $i=1,\ldots,N$, the linking amount is $z_i=\varepsilon\theta_i+\varepsilon\|x_0-\widehat x_i\|_2^2\lambda_1+\varepsilon\lambda_2+\eta^2/4+\eta\beta$. Each sample must satisfy

$$\sqrt{(2\widehat y_i^\top\alpha-2\beta-\eta)^2+(z_i-w)^2}\le z_i+w.$$

The manager seeks the infimum of $\rho\lambda_1+\varepsilon\lambda_2+\frac1N\sum_{i=1}^N\theta_i$ subject to these constraints.
