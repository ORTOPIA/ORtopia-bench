# P0030　需求不确定下的生产配送

实例 `P0030-Iowa-Production-Dispatch`　|　最优解

## 求解方法

每周每车枚举客户子集并求最短闭路。联合求解两周路径与26组共享计划。补货数量先按连续变量松弛，当所得整数候选通过全部原约束且目标吻合时，该松弛界即证最优。

## 结果

目标值为 3368243.6153846155。

## 重新求解

在仓库根目录运行。默认读取所附决策作为初始方案，可用 --start 指定同一实例的其他初始方案。输出路径必须为新文件。需要安装 gurobipy。使用 Gurobi 时需有相应许可。

```sh
python "optimization_problem_sets/01b_warehousing_supply_chain_planning/Production-Distribution-With-Uncertain-Demand_OR(UTD-24)_2015/solver_code/real/P0030-Iowa-Production-Dispatch/optimize_real.py" "optimization_problem_sets/01b_warehousing_supply_chain_planning/Production-Distribution-With-Uncertain-Demand_OR(UTD-24)_2015/data_instances/real/P0030-Iowa-Production-Dispatch/instance.json" P0030-candidate.json
```

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0030 real "P0030-Iowa-Production-Dispatch" --strict --solution "optimization_problem_sets/01b_warehousing_supply_chain_planning/Production-Distribution-With-Uncertain-Demand_OR(UTD-24)_2015/solutions/real/P0030-Iowa-Production-Dispatch/optimal_solution.json"
```

输入文件 SHA-256 为 `d89c7eb07673dbc33cffaab2b63c5752b5f402afa61e731d095649d9faabf9bf`。
