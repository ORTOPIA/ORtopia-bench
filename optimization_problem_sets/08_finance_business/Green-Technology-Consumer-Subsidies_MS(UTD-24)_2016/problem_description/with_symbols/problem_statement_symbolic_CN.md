# 考虑供应商自主定价的消费者补贴期望支出最小化问题

考虑单个销售期、一个政府和一个供应商，双方拥有完全信息。给定单位生产成本 $c$、双方共同知道的推广目标 $\Gamma$、基准需求函数 $y$ 和加性扰动 $\epsilon$ 的分布，其累积分布函数为 $F$。产品残值和缺货罚金满足 $v=u=0$。以 $r$ 表示每笔单位购买所获补贴，$p$ 表示标价，$q$ 表示计划产量。政府先确定 $r$，供应商随后确定 $(p,q)$，最后扰动实现并形成销量。定义

$$z=p-r,\qquad D(z,\epsilon)=y(z)+\epsilon,\qquad S(r,p,q)=\mathbb E_\epsilon[\min\{q,D(z,\epsilon)\}].$$

需求仅通过 $z$ 受标价和补贴影响。在适用定义域内，$y$ 为正、二阶可导、单调递减且可逆，并满足 $y(c)<\Gamma$。扰动的均值为零。令 $\mathcal A(r)$ 表示补贴为 $r$ 时供应商可选的标价与产量组合。

对每个已公布的 $r$，供应商选择全局最优响应

$$(p_r,q_r)\in\operatorname*{arg\,max}_{(p,q)\in\mathcal A(r)}\{pS(r,p,q)-cq\}.$$

政府需确定使期望补贴总支出最低的补贴额及相应的供应商响应。

$$\mathrm{Exp}^*=\min_{r\ge0}\ rS(r,p_r,q_r)\qquad\text{满足}\qquad S(r,p_r,q_r)\ge\Gamma.$$
