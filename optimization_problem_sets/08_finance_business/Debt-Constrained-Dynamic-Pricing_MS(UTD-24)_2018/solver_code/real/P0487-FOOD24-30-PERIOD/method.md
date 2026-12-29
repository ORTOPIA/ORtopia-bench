# P0487　库存与期末债务下的商品定价问题

实例 `P0487-FOOD24-30-PERIOD`　|　最优解

## 求解方法

以剩余期数、库存和未偿债务为状态，从终端清偿条件向前递推。对各报价按经验出价分布计算成交后的库存与债务变化，保存最优报价发生变化的债务阈值。

## 结果

目标值为 410.8047330628027。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0487 real "P0487-FOOD24-30-PERIOD" --strict --solution "optimization_problem_sets/08_finance_business/Debt-Constrained-Dynamic-Pricing_MS(UTD-24)_2018/solutions/real/P0487-FOOD24-30-PERIOD/optimal_solution.json"
```

输入文件 SHA-256 为 `b4bf35c4f0aee9c05e82ddb4eff0dd995049302ea79a8367b71197fa5dafa3e2`。
