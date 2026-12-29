# P0095　按交叉商品群偏好选择销售商品

实例 `I011`　|　最优解

## 求解方法

将开放商品组合映射到各偏好群可选择的商品，按群组需求计算购买收益，保留同一组合在不同群组间的联动。

本条复用输入完全一致的存档求解证据。当前检查重算已给方案的可行性和可核验的目标部分。

## 结果

目标值为 0.1777683036140962。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0095 real "I011" --strict --solution "optimization_problem_sets/08_finance_business/Retail-Assortment-With-Overlapping-Product-Groups_POM(UTD-24)_2024/solutions/real/I011/optimal_solution.json"
```

输入文件 SHA-256 为 `ef3524f208fdc129dbc1294737b7f41370b5c0db6850f295641b44338998685e`。
