# P0036　需求分布不确定时的库存采购安排

实例 `I013`　|　参考解

## 求解方法

以连续采购方案为起点，按观测批次重算风险项和透视变量，复核共同采购量、松弛量及目标上界。

## 结果

目标值为 416988117.0。

答案文件为 `reference_solution.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0036 real "I013" --strict --solution "optimization_problem_sets/01b_warehousing_supply_chain_planning/Inventory-Procurement-With-Demand-Risk_IJOC(UTD-24)_2025/solutions/real/I013/reference_solution.json"
```

输入文件 SHA-256 为 `df08125c9a4a6dfbf65382c5af94829fcffc55aa3acc0fa4f48118823231f93a`。
