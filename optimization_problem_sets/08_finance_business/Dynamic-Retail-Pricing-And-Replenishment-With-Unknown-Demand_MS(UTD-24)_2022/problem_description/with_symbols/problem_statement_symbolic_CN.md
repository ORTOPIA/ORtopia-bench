# 零售商每期应定什么价、把库存补到多少？

零售商在 $T$ 个销售期内逐期决定售价和补货量。开业时已知初始净库存 $x_1$、固定订货费 $k>0$、单位采购成本 $c>0$ 和期末费用函数 $h$。需求曲线 $D_0$ 与扰动分布 $\mu_0$ 事先未知。

售价 $p_t\in[0,1]$。平均需求 $D_0$ 连续递减，$D_0(0)=\bar d_0$，$D_0(1)=\underline d_0$。实际需求为 $d_t=D_0(p_t)+\beta_t$，扰动 $\beta_t$ 服从零均值连续分布 $\mu_0$，其密度满足 $\|f_{\mu_0}\|_\infty<A<\infty$。每个允许售价下均有 $0<\underline d\le d_t\le\bar d$ 几乎必然成立。

需求函数 $D_0(p)=\mathfrak D(\eta(p)\mid\theta_0)$ 的特征映射 $\eta$ 和参数族已知，参数 $\theta_0$ 未知。对所有售价 $p,p^\prime$，给定有限常数 $L$ 满足 $\|\eta(p)\|_2\le L$、$\|\eta(p)-\eta(p^\prime)\|_2\le L|p-p^\prime|$ 和 $|D_0(p)-D_0(p^\prime)|\le L^2|p-p^\prime|$。

每期期初观察净库存 $x_t$ 后，零售商选择售价 $p_t$ 和补货目标 $y_t\ge x_t$。策略 $\pi$ 只能依据初始库存和此前各期的售价、补货目标及实际需求。采购量 $y_t-x_t$ 即时到货，随后才观察到 $d_t$。下期净库存为 $x_{t+1}=y_t-d_t$，欠货按负库存结转。

期末费用 $h$ 是非负凸函数，满足 $|h(x)-h(x^\prime)|\le L^\prime|x-x^\prime|$，其中 $L^\prime\ge1$。每期利润为 $\mathfrak r_t=p_td_t-c(y_t-x_t)-k\mathbf1\{y_t>x_t\}-h(x_{t+1})$。最后一期也计收全部费用，剩余货物没有额外回款。零售商的目标是最大化平均期望利润 $R_T(\pi)=T^{-1}\sum_{t=1}^T\mathbb E[\mathfrak r_t]$。
