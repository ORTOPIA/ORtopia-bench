# 供应商现金与赊购定价及零售商库存融资决策问题

一名供应商向一名零售商销售一种产品。供应商的单位生产成本为 $c$，零售商的初始现金为 $K>0$。零售价为一，残值和无风险利率均为零。各方风险中性、信息对称，不存在道德风险。除违约回收损失外，金融市场完全竞争。银行与供应商在违约时分别损失所扣押价值的比例 $\alpha_b,\alpha_t\in[0,1]$。

随机需求 $\widetilde D$ 非负，具有给定的绝对连续分布函数 $F$ 和密度 $f$，实现值为 $D$。未满足的需求流失。记生存函数 $\bar F(x)=1-F(x)$。在 $\bar F(x)>0$ 处，失效率 $h(x)=f(x)/\bar F(x)$ 随需求水平递增，广义失效率为 $g(x)=xh(x)$。

供应商先选择现金单价 $w_c$ 和赊购单价 $w_t$，满足 $c\le w_c\le w_t\le1$。零售商观察合同后选择连续订货量 $q\ge0$ 和按现金价采购的数量 $q_c\in[0,q]$，赊购量为 $q_t=q-q_c$。交货和现金支付在需求实现前完成。按现金价采购可动用自有资金和银行贷款，外部债务只能在需求实现后用销售收入偿还，银行优先于供应商受偿。

银行贷款本金为 $B=\max\{w_cq_c-K,0\}$。银行偿付阈值为 $\theta_b\ge0$，总偿付阈值为 $\theta_t=\theta_b+w_tq_t$。无贷款时 $\theta_b=0$，有贷款时 $\theta_b=(1+r_b)B$，其中 $r_b$ 是银行利率。若 $D<\theta_b$，银行收回 $(1-\alpha_b)D$，供应商从赊购款中收回零。若 $\theta_b\le D<\theta_t$，银行收回 $\theta_b$，供应商收回 $(1-\alpha_t)(D-\theta_b)$。若 $D\ge\theta_t$，两项债务均获全额清偿。

记银行在偿付阈值为 $x$ 时的期望回收为 $R_b(x)$，边际回收为 $\hat F_b(x)$，其中

$$R_b(x)=(1-\alpha_b)\int_0^x z\,dF(z)+x\bar F(x),\qquad \hat F_b(x)=\bar F(x)[1-\alpha_b g(x)].$$

若 $w_cq_c<K$，零售商不使用外部融资，$q_t=0$。若 $w_cq_c\ge K$，银行的竞争性定价要求

$$w_cq_c-K=R_b(\theta_b)=\int_0^{\theta_b}\hat F_b(x)\,dx.$$

零售商在所有允许的订货及融资安排中最大化期望利润

$$\Pi_r=\begin{cases}
\displaystyle\int_0^q\bar F(x)\,dx-w_cq,&w_cq_c<K,\\[4pt]
\displaystyle\int_{\theta_t}^q\bar F(x)\,dx-K,&w_cq_c\ge K.
\end{cases}$$

以上标 $w$ 表示给定合同下的最优响应。记 $\bar F^{-1}$ 和 $\hat F_b^{-1}$ 分别为生存函数和银行边际回收函数的反函数。记 $\kappa^{nb}(w_c)=w_c\bar F^{-1}(w_c)$ 为无需外部融资的现金门槛，$\kappa^b(w_c,w_t)$ 为仅用银行贷款即可满足外部融资需求的现金门槛。

当 $K\ge\kappa^{nb}(w_c)$ 时，不使用外部融资，$q^w=q_c^w=\bar F^{-1}(w_c)$ 且 $\theta_b^w=\theta_t^w=0$。

当 $\kappa^b(w_c,w_t)\le K<\kappa^{nb}(w_c)$ 时，外部融资仅采用银行贷款，$\theta_t^w=\theta_b^w$，订货量和银行偿付阈值满足

$$q^w=q_c^w=\bar F^{-1}\!\left(\frac{w_c}{1-\alpha_b g(\theta_b^w)}\right),\qquad w_cq^w-R_b(\theta_b^w)=K.$$

当 $0<K<\kappa^b(w_c,w_t)$ 时，零售商使用商业信用。令 $C(x)=(K+R_b(x))/\hat F_b(x)-x$，则

$$\theta_b^w=\hat F_b^{-1}(w_c/w_t),\qquad q_c^w=\frac{K+R_b(\theta_b^w)}{w_c},$$

$$w_t\bar F(\theta_t^w)=\bar F(q^w),\qquad [\theta_t^w+C(\theta_b^w)]\bar F(\theta_t^w)=q^w\bar F(q^w).$$

供应商预见零售商的最优响应，选择两项合同价格使期望利润 $\Pi_s$ 最大，目标为

$$\max_{c\le w_c\le w_t\le1}\ \left[-cq^w+w_cq_c^w+(1-\alpha_t)\int_{\theta_b^w}^{\theta_t^w}(x-\theta_b^w)\,dF(x)+(\theta_t^w-\theta_b^w)\bar F(\theta_t^w)\right].$$
