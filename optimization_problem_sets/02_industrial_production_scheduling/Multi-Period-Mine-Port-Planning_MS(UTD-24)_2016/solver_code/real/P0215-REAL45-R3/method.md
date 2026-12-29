# P0215　多期矿山计划选择与港口矿石配送

实例 `P0215-REAL45-R3`　|　最优解

## 求解方法

按期选择矿山计划，连接矿石产出、库存及至港口的配送量。逐期核对矿山和港口的流量平衡与运力，计算完整计划目标。

本条复用输入完全一致的存档求解证据。当前检查重算已给方案的可行性和可核验的目标部分。

## 结果

目标值为 -57547017.256844416。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0215 real "P0215-REAL45-R3" --strict --solution "optimization_problem_sets/02_industrial_production_scheduling/Multi-Period-Mine-Port-Planning_MS(UTD-24)_2016/solutions/real/P0215-REAL45-R3/optimal_solution.json"
```

输入文件 SHA-256 为 `e197e5ab0af1ed8013044c513fa7399fe3cbcb037ea0d37f6828c5f37291e034`。
