# Supplier Cash and Trade-Credit Pricing and Retailer Inventory Financing

One supplier sells a single product to one retailer. Unit production cost is $c$ and the retailer has initial cash $K>0$. The retail price is one. The salvage value and risk-free rate are zero. All parties are risk-neutral, information is symmetric and there is no moral hazard. The financial market is perfectly competitive apart from recovery losses on default. The bank and the supplier lose fractions $\alpha_b,\alpha_t\in[0,1]$, respectively, of the values they seize on default.

Demand $\widetilde D$ is nonnegative with a given absolutely continuous distribution function $F$, density $f$ and realization $D$. Unmet demand is lost. Write $\bar F(x)=1-F(x)$ for the survival function. Where $\bar F(x)>0$, the failure rate $h(x)=f(x)/\bar F(x)$ is increasing in the demand level and the generalized failure rate is $g(x)=xh(x)$.

The supplier first chooses unit cash and trade-credit prices $w_c,w_t$ satisfying $c\le w_c\le w_t\le1$. After observing the contract, the retailer chooses a continuous order quantity $q\ge0$ and a quantity $q_c\in[0,q]$ purchased at the cash price. The quantity on trade credit is $q_t=q-q_c$. Delivery and cash payment precede demand realization. Cash-price purchases can be funded with internal cash and bank borrowing. External debts are repaid only from sales revenue after demand is realized, with bank debt senior to trade credit.

The bank loan principal is $B=\max\{w_cq_c-K,0\}$. The bank repayment threshold is $\theta_b\ge0$ and the total repayment threshold is $\theta_t=\theta_b+w_tq_t$. Without a bank loan $\theta_b=0$. With a loan $\theta_b=(1+r_b)B$, where $r_b$ is the bank interest rate. If $D<\theta_b$, the bank recovers $(1-\alpha_b)D$ and the supplier receives no trade-credit repayment. If $\theta_b\le D<\theta_t$, the bank receives $\theta_b$ and the supplier recovers $(1-\alpha_t)(D-\theta_b)$. If $D\ge\theta_t$, both debts are repaid in full.

Let $R_b(x)$ be the bank's expected recovery at repayment threshold $x$ and $\hat F_b(x)$ its marginal recovery, given by

$$R_b(x)=(1-\alpha_b)\int_0^x z\,dF(z)+x\bar F(x),\qquad \hat F_b(x)=\bar F(x)[1-\alpha_b g(x)].$$

If $w_cq_c<K$, the retailer uses no external financing and $q_t=0$. If $w_cq_c\ge K$, competitive bank pricing requires

$$w_cq_c-K=R_b(\theta_b)=\int_0^{\theta_b}\hat F_b(x)\,dx.$$

The retailer maximizes expected profit over all admissible ordering and financing arrangements, with

$$\Pi_r=\begin{cases}
\displaystyle\int_0^q\bar F(x)\,dx-w_cq,&w_cq_c<K,\\[4pt]
\displaystyle\int_{\theta_t}^q\bar F(x)\,dx-K,&w_cq_c\ge K.
\end{cases}$$

Superscript $w$ denotes the retailer's best response to the given contract. Let $\bar F^{-1}$ and $\hat F_b^{-1}$ denote the inverse survival and inverse marginal bank recovery functions, respectively. The cash threshold for purchasing without external financing is $\kappa^{nb}(w_c)=w_c\bar F^{-1}(w_c)$. The threshold between trade credit and bank-only financing is $\kappa^b(w_c,w_t)$.

When $K\ge\kappa^{nb}(w_c)$, the retailer uses no external financing, $q^w=q_c^w=\bar F^{-1}(w_c)$ and $\theta_b^w=\theta_t^w=0$.

When $\kappa^b(w_c,w_t)\le K<\kappa^{nb}(w_c)$, a bank loan is the only external financing, $\theta_t^w=\theta_b^w$ and the order quantity and bank threshold satisfy

$$q^w=q_c^w=\bar F^{-1}\!\left(\frac{w_c}{1-\alpha_b g(\theta_b^w)}\right),\qquad w_cq^w-R_b(\theta_b^w)=K.$$

When $0<K<\kappa^b(w_c,w_t)$, the retailer uses trade credit. With $C(x)=(K+R_b(x))/\hat F_b(x)-x$, the response satisfies

$$\theta_b^w=\hat F_b^{-1}(w_c/w_t),\qquad q_c^w=\frac{K+R_b(\theta_b^w)}{w_c},$$

$$w_t\bar F(\theta_t^w)=\bar F(q^w),\qquad [\theta_t^w+C(\theta_b^w)]\bar F(\theta_t^w)=q^w\bar F(q^w).$$

Anticipating the retailer's best response, the supplier chooses the two contract prices to maximize expected profit $\Pi_s$. The objective is

$$\max_{c\le w_c\le w_t\le1}\ \left[-cq^w+w_cq_c^w+(1-\alpha_t)\int_{\theta_b^w}^{\theta_t^w}(x-\theta_b^w)\,dF(x)+(\theta_t^w-\theta_b^w)\bar F(\theta_t^w)\right].$$
