# 利用历史配对信息选择稳健投资组合

投资经理使用给定的 $N$ 个历史样本，其中 $N$ 为正整数。每个样本的辅助信息 $\widehat x_i$ 与资产收益 $\widehat y_i$ 必须保持配对；当前辅助信息为 $x_0$，信息维数 $d_x$ 与收益维数 $d_y$ 均为正整数。选择的配置向量 $\alpha$ 属于给定允许配置集合 $\mathcal A$，辅助收益水平 $\beta$ 属于给定允许范围 $\mathcal B$。

评估使用给定实数传输半径系数 $\rho$、条件系数 $\varepsilon$ 和收益权衡系数 $\eta$。共同传输权重 $\lambda_1$ 非负，共同调整量 $\lambda_2$ 为任意实数。每个样本的评估额 $\theta_i$ 与联结额 $z_i$ 非负，另有全部样本共享的比例 $w$ 在零和一之间，包含两端。配置向量的长度与各样本收益向量相同。

配置向量与共同变量须满足 $\sqrt{4\|\alpha\|_2^2+(1-w-\varepsilon\lambda_1)^2}\le 1-w+\varepsilon\lambda_1$。

每个样本 $i=1,\ldots,N$ 的联结额为 $z_i=\varepsilon\theta_i+\varepsilon\|x_0-\widehat x_i\|_2^2\lambda_1+\varepsilon\lambda_2+\eta^2/4+\eta\beta$。每个样本均须满足

$$\sqrt{(2\widehat y_i^\top\alpha-2\beta-\eta)^2+(z_i-w)^2}\le z_i+w.$$

投资经理的目标是在上述约束下求 $\rho\lambda_1+\varepsilon\lambda_2+\frac1N\sum_{i=1}^N\theta_i$ 的下确界。
