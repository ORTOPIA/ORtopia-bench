# P0411　将航空货物分配到给定路径并记录未满足量

实例 `P0411-REAL45-R3`　|　最优解

## 求解方法

全部货物未运作基准。每个整数路径量的收益为单价加未运罚金减路径费。非正收益路径可无损退回未运，全部正收益路径同时受订单量与共享航段容量限制。

## 结果

目标值为 -5124194.0。

## 重新求解

在仓库根目录运行。默认读取所附决策作为初始方案，可用 --start 指定同一实例的其他初始方案。输出路径必须为新文件。需要安装 gurobipy。使用 Gurobi 时需有相应许可。

```sh
python "optimization_problem_sets/01a_freight_delivery/Air-Cargo-Path-Allocation_TRB_2022/solver_code/real/P0411-REAL45-R3/optimize_real.py" "optimization_problem_sets/01a_freight_delivery/Air-Cargo-Path-Allocation_TRB_2022/data_instances/real/P0411-REAL45-R3/instance.json" P0411-candidate.json
```

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0411 real "P0411-REAL45-R3" --strict --solution "optimization_problem_sets/01a_freight_delivery/Air-Cargo-Path-Allocation_TRB_2022/solutions/real/P0411-REAL45-R3/optimal_solution.json"
```

输入文件 SHA-256 为 `2d60bac62e0d460762056114cc196e7839b8a5880ebeb9362dec9af39edd9279`。
