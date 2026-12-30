# P0466　单一商品动态定价问题

实例 `P0466-REAL45-R3`　|　上下界

## 求解方法

由 curves.cpp 按所附递推参数重建整数反馈策略，核对完整策略文件的 SHA-256。用可行策略收益与全域包络给出两侧界。运行 model.py 可重建策略。

## 结果

下界约为 4694.055520923，上界约为 4694.124499429。相对界宽约为 0.00146949%。完整精度见答案文件。

答案文件为 `bounds.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0466 real "P0466-REAL45-R3" --strict --solution "optimization_problem_sets/08_finance_business/Single-Item-Dynamic-Pricing-With-Finite-Inventory_OR(UTD-24)_2026/solutions/real/P0466-REAL45-R3/bounds.json"
```

输入文件 SHA-256 为 `513930ffd84c9aba2e0f795e2663065b308687b052ead714b4780c081586261f`。
