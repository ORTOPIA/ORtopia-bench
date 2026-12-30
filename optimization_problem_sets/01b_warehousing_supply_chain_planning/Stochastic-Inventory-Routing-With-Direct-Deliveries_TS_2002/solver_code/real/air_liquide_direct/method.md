# P0492　客户库存补货与直接配送行程规划问题

实例 `air_liquide_direct`　|　参考解

## 求解方法

使用库存价值表，在给定初始库存下比较首个服务客户和供货量。报告一步前瞻下的参考得分。

## 结果

目标值为 -408481.1819762262。

答案文件为 `reference_solution.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0492 real "air_liquide_direct" --strict --solution "optimization_problem_sets/01b_warehousing_supply_chain_planning/Stochastic-Inventory-Routing-With-Direct-Deliveries_TS_2002/solutions/real/air_liquide_direct/reference_solution.json"
```

输入文件 SHA-256 为 `61e5d9d097b4e6d527cf161939d946692a160ffa4d4583878d4a66070064a77d`。
