# P0030　需求不确定下的生产配送

实例 `P0030-Iowa-Production-Dispatch`　|　参考解

## 求解方法

固定候选路线后，逐期、逐需求情景核对生产和配送计划。分别结算库存、短缺与行驶成本，保留共同的前期决策。

## 结果

目标值为 3368243.6153846155。

答案文件为 `reference_solution.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0030 real "P0030-Iowa-Production-Dispatch" --strict --solution "optimization_problem_sets/01b_warehousing_supply_chain_planning/Production-Distribution-With-Uncertain-Demand_OR(UTD-24)_2015/solutions/real/P0030-Iowa-Production-Dispatch/reference_solution.json"
```

输入文件 SHA-256 为 `d89c7eb07673dbc33cffaab2b63c5752b5f402afa61e731d095649d9faabf9bf`。
