# P0114　单终点站一个滚动时段的电动公交发车与充电安排

实例 `P0114-REAL45-R3`　|　最优解

## 求解方法

枚举所有班次数，按排序后的到站时刻检验可指派性。以充电截止点前的车辆可充电量和截止点后的充电桩总容量建立指派松弛。余下的班次数用完整逐车逐分钟充电及服务分配的整数规划联合求解。

## 结果

目标值为 199.84346158265478。

## 重新求解

在仓库根目录运行。默认读取所附决策作为初始方案，可用 --start 指定同一实例的其他初始方案。输出路径必须为新文件。需要安装 gurobipy, numpy, scipy。使用 Gurobi 时需有相应许可。

```sh
python "optimization_problem_sets/03a_public_transit_shared_mobility/Electric-Bus-Dispatch-And-Terminal-Charging_TRC_2024/solver_code/real/P0114-REAL45-R3/optimize_real.py" "optimization_problem_sets/03a_public_transit_shared_mobility/Electric-Bus-Dispatch-And-Terminal-Charging_TRC_2024/data_instances/real/P0114-REAL45-R3/instance.json" P0114-candidate.json
```

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0114 real "P0114-REAL45-R3" --strict --solution "optimization_problem_sets/03a_public_transit_shared_mobility/Electric-Bus-Dispatch-And-Terminal-Charging_TRC_2024/solutions/real/P0114-REAL45-R3/optimal_solution.json"
```

输入文件 SHA-256 为 `2aa39cbc1c6e85a74c866faa3014cedb93789b0462c79a3f8a6e2bb0d7a3be89`。
