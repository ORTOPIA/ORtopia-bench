# P0469　零售商商品组合选择与顾客展示安排问题

实例 `field_case_20261207`　|　最优解

## 求解方法

先按已知历史训练频数乘单品期望收益选品牌，发布全期固定推荐。逐次用TOTE非负性给全域下界。

1. 单推荐位使空集和两个单品成为所有动作。单品收益为归一化价格乘以该品频数除以该品频数与最大频数之和。
2. 仅用训练数据选定CH，核对留出环境中同一动作也达到典型收益最大值。
3. 每次的基准典型收益减所选典型收益非负。固定策略不依赖任何观测，异常时刻仍按典型分布计分，逐次差值恒零。取期望或最坏污染均为零。

## 结果

目标值为 0.0。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0469 real "field_case_20261207" --strict --solution "optimization_problem_sets/08_finance_business/Dynamic-Assortment-Selection-With-Outlier-Customers_OR(UTD-24)_2023/solutions/real/field_case_20261207/optimal_solution.json"
```

输入文件 SHA-256 为 `2c0042379ad4125c28a97a3571cd78b29bf4b10ee4aac3497b15847791707ff4`。
