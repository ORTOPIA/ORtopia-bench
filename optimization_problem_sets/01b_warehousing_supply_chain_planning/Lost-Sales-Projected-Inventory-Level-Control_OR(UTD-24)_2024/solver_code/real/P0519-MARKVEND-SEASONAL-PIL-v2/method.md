# P0519　投影库存目标

实例 `P0519-MARKVEND-SEASONAL-PIL-v2`　|　逐项上下界

## 求解方法

联合凸性归纳、连续状态 Bellman 势函数残差包络、全域凸割线证书。

## 结果

共 10446 项，每项的结果顺序与实例输入一致。

答案文件为 `bounds.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0519 real "P0519-MARKVEND-SEASONAL-PIL-v2" --strict --solution "optimization_problem_sets/01b_warehousing_supply_chain_planning/Lost-Sales-Projected-Inventory-Level-Control_OR(UTD-24)_2024/solutions/real/P0519-MARKVEND-SEASONAL-PIL-v2/bounds.json"
```

输入文件 SHA-256 为 `b143ede5be3dfe3ee8dc06e9be1ce65cb093e8d984389adf75af554e039940b0`。
