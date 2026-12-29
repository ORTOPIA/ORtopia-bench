# P0440　现款与赊销报价

实例 `P0440-real-contract-network-v2`　|　逐项最优解

## 求解方法

Erlang IFR需求，零售商全响应映射到放松的阈值面。一次性对现金分支求界，外部融资由边界排除和驻点区间收缩求全域界，再对提交报价独立核验。

1. 缩放到单位速率。G(q)=qS(q) 单峰，现金分支利润至多 max(G−cq)。
2. 外部融资两支均满足G(q)=(T+C(b))S(T)。不固定价格，仅放松至该曲面及原次序。若q在G下降支，换成同值小根只提高利润。
3. 边界 T=0 已由现金上界覆盖。b=0、b=T 及 q 位于峰点均存在改善方向。所有其余极大点须同时满足两条驻点等式与曲面式。通过逐行区间符号证书排除全部外部驻点或将它们限制在同一个小包络内。
4. 提交精确有理报价，并对现金的逆需求根、融资的银行折扣及订货根分别以区间异号复核。核验器另行独立回算。

## 结果

各分量保存在结果文件的 benchmark.value 中。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0440 real "P0440-real-contract-network-v2" --strict --solution "optimization_problem_sets/08_finance_business/Trade-Credit-And-Inventory-Financing_MS(UTD-24)_2018/solutions/real/P0440-real-contract-network-v2/optimal_solution.json"
```

输入文件 SHA-256 为 `c7986f2405c944f90a3e4a70b648db3e96d861562f789a6c40b2ed02d1e99c0c`。
