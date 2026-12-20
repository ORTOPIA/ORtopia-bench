# 库存与期末债务下的商品定价问题

卖方有固定初始库存 $Y\in\mathbb N$ 和期末到期的债务 $B\ge0$。销售期 $t=1,\ldots,T$，$T$ 为正整数。每期恰有一位顾客到达，各期愿付价格 $\mathcal W_t$ 独立同分布，分布已知。给定 $\mathcal F_t=\sigma(\mathcal W_1,\ldots,\mathcal W_{t-1})$，选择定价策略 $\mathbf p=(p_t)_{t=1}^T$，其中各 $p_t$ 对 $\mathcal F_t$ 可测。

各期价格 $p_t\in\mathcal P$，其中 $\mathcal P=[\underline p,\bar p]$ 或 $[\underline p,\infty)$，$\underline p$ 是有限实数。销售概率 $\lambda(p)=\Pr(\mathcal W_t\ge p)$ 在区间内部严格为正。令 $\mathcal Y_1=Y,\ \mathcal B_1=B$。销量、库存和有符号债务余额满足

$$s_t=\mathbf1_{\{\mathcal Y_t>0,\ \mathcal W_t\ge p_t\}},\qquad\mathcal Y_{t+1}=\mathcal Y_t-s_t,\qquad\mathcal B_{t+1}=\mathcal B_t-p_ts_t,\quad t=1,\ldots,T.$$

未满足的需求流失且不罚款，期末余货无残值，收入不折现。最大化期望终端股东收益

$$\max_{\mathbf p}\ \mathbb E\left[\max\left\{\sum_{t=1}^T p_t s_t-B,0\right\}\right].$$
