# P0523　现金调拨

实例 `P0523-AYUDHYA-NETWORK-ROLLING-BANDS-v2`　|　逐项最优解

## 求解方法

主动约束分支、嵌套连续根存在性与有向舍入区间核验。

## 结果

共 9752 项，每项的结果顺序与实例输入一致。

答案文件为 `optimal_solution.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0523 real "P0523-AYUDHYA-NETWORK-ROLLING-BANDS-v2" --strict --solution "optimization_problem_sets/01b_warehousing_supply_chain_planning/Constrained-Average-Cost-Brownian-Inventory_OR(UTD-24)_2008/solutions/real/P0523-AYUDHYA-NETWORK-ROLLING-BANDS-v2/optimal_solution.json"
```

输入文件 SHA-256 为 `8b769d0b186792bc5327766ec70eeba5df482127490328540afb2045f0a31e7c`。
