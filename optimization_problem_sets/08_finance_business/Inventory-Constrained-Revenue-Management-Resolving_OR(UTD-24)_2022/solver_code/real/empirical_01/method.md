# P0515　库存约束下的动态定价与滚动重求解

实例 `empirical_01`　|　上下界

## 求解方法

按两个品牌的联合库存计算反馈价格，在每个时期共用同一需求冲击。用向下取整的逐节点积分计算可行策略收益，以全域上界限制可达收益。

## 结果

下界约为 1122.80131958，上界约为 1127.954483915。相对界宽约为 0.458956%。完整精度见答案文件。

答案文件为 `bounds.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0515 real "empirical_01" --strict --solution "optimization_problem_sets/08_finance_business/Inventory-Constrained-Revenue-Management-Resolving_OR(UTD-24)_2022/solutions/real/empirical_01/bounds.json"
```

输入文件 SHA-256 为 `88304dfd651926195d71610e38234abbd85b2580c78eed5b3a3eb8bad8d740bb`。
