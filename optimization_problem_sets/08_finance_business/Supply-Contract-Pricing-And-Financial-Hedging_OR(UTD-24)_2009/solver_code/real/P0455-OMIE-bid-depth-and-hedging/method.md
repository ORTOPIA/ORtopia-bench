# P0455　生产商批发定价与零售商金融对冲采购决策问题

实例 `P0455-OMIE-bid-depth-and-hedging`　|　最优解

## 求解方法

按状态对所有乘子建立二次收益上界，再用同一可行定价及零均值对冲精确达到。

1. 记条件市场规模为A。若w<c或不成交则生产商利润不正。其余情形中λ≥0，故数量不大于(A−w)/(2ξ)。
2. 利润至多为(w−c)(A−w)/(2ξ)，完成平方得上界(A−c)²/(8ξ)。逐项核对A≥c。
3. 令λ=0、w=(A+c)/2，逐信号取到上界。按原频数计算期望支出，不超过预算，构造对冲G=wq−E(wq)，逐项核对可用现金，期望对冲严格等于零。

## 结果

目标值为 710980.6798819585。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0455 real "P0455-OMIE-bid-depth-and-hedging" --strict --solution "optimization_problem_sets/08_finance_business/Supply-Contract-Pricing-And-Financial-Hedging_OR(UTD-24)_2009/solutions/real/P0455-OMIE-bid-depth-and-hedging/optimal_solution.json"
```

输入文件 SHA-256 为 `ed5aac40995fd497aaa722080a67f33e5694fc7d57567169273f16c9d649efbf`。
