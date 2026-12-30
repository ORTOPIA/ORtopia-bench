# P0473　新能源车补贴

实例 `P0473-R2-MASS-LINK`　|　最优解

## 求解方法

按产量非负的经济定义求下层利润最大化响应，将需求、价格、产量和销量联立求解，再核算补贴总额。实例目录的数学模型列明 q ≥ 0。

## 结果

目标值为 36663573155502002/20691697565。

答案文件为 `optimal_solution.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0473 real "P0473-R2-MASS-LINK" --strict --solution "optimization_problem_sets/08_finance_business/Green-Technology-Consumer-Subsidies_MS(UTD-24)_2016/solutions/real/P0473-R2-MASS-LINK/optimal_solution.json"
```

输入文件 SHA-256 为 `068706c46ff48987aa33e9b10690a7117ab7d8331194f9f62895cf1c1462c115`。
