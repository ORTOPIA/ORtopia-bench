# Product Purchase Subsidy, Pricing, and Distribution Problem

A sponsor wants to maximize expected consumption of a product within budget $b$. It first sets a subsidy $r_P\ge0$ paid on every unit brought to market, including unsold units. After observing the subsidy and before demand is realized, a profit-seeking firm chooses the continuous price $p\in[\underline p,\bar p]$ and distribution quantity $q\ge0$. Each distributed unit costs $c$.

At each admissible price $p$, nonnegative demand $D(p)$ has a given distribution $F_D(\cdot,p)$, mean $\mu_D(p)$ and finite upper support endpoint $\bar d(p)$. The quantity distributed may exceed that endpoint.

Sales equal $\min(q,D(p))$ and expected sales are $\hat s(q,p)=\mathbb E[\min(q,D(p))]$. Under the demand distribution at price $p$, the firm maximizes expected profit $\phi(p,q,r_P)=p\hat s(q,p)-(c-r_P)q$. Realized profit can be negative.

The sponsor’s budget does not constrain the firm’s choice of price and quantity. The firm selects the smallest price among all globally optimal choices and then the smallest optimal quantity at that price; its actual price and quantity must be these selected values. If there is no finite maximizing choice, there is no selected outcome that can satisfy the sponsor's requirements.

For a subsidy inducing a finite maximizing response $(p_{FP}^*(r_P),q_{FP}^*(r_P))$, the sponsor requires spending $b_{FP}(r_P)=r_Pq_{FP}^*(r_P)\le b$ and maximizes expected consumption $s_{FP}^*(r_P)=\hat s(q_{FP}^*(r_P),p_{FP}^*(r_P))$.
