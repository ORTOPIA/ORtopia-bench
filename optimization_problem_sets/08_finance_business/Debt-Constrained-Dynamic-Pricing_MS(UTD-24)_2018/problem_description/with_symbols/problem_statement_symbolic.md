# Product Pricing with Inventory and Terminal Debt

A seller has fixed initial inventory $Y\in\mathbb N$ and debt $B\ge0$ due at the end of $T$ selling periods, with $T$ a positive integer. Exactly one customer arrives per period. Willingness to pay $\mathcal W_t$ is iid with a known common law. For $\mathcal F_t=\sigma(\mathcal W_1,\ldots,\mathcal W_{t-1})$, choose a pricing policy $\mathbf p=(p_t)_{t=1}^T$ with each $p_t$ measurable with respect to $\mathcal F_t$.

Each $p_t\in\mathcal P$, where $\mathcal P=[\underline p,\bar p]$ or $[\underline p,\infty)$ with finite real $\underline p$. The sale probability $\lambda(p)=\Pr(\mathcal W_t\ge p)$ is strictly positive in the interior. Set $\mathcal Y_1=Y,\ \mathcal B_1=B$. Sales, inventory and signed outstanding debt satisfy

$$s_t=\mathbf1_{\{\mathcal Y_t>0,\ \mathcal W_t\ge p_t\}},\qquad\mathcal Y_{t+1}=\mathcal Y_t-s_t,\qquad\mathcal B_{t+1}=\mathcal B_t-p_ts_t,\quad t=1,\ldots,T.$$

Unmet demand is lost without penalty, terminal stock has no salvage value and receipts are undiscounted. Maximize expected terminal equity

$$\max_{\mathbf p}\ \mathbb E\left[\max\left\{\sum_{t=1}^T p_t s_t-B,0\right\}\right].$$
