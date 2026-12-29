# P0123　固定线路与需求响应交通协调安排

实例 `P0123-London-c2c-Oyster-2009`　|　最优解

## 求解方法

穷尽共享的停站和偏移组合。各组合保留五天的全部调度、模块转移、最早唯一可乘班次和运营费用，需求上限小于单模块容量，枚举比较所有最优值。

## 结果

目标值为 62.03。

## 重新求解

在仓库根目录运行。默认读取所附决策作为初始方案，可用 --start 指定同一实例的其他初始方案。输出路径必须为新文件。需要安装 gurobipy。使用 Gurobi 时需有相应许可。

```sh
python "optimization_problem_sets/03a_public_transit_shared_mobility/Fixed-Route-And-Demand-Responsive-Transit_TRC_2024/solver_code/real/P0123-London-c2c-Oyster-2009/optimize_real.py" "optimization_problem_sets/03a_public_transit_shared_mobility/Fixed-Route-And-Demand-Responsive-Transit_TRC_2024/data_instances/real/P0123-London-c2c-Oyster-2009/instance.json" P0123-candidate.json
```

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0123 real "P0123-London-c2c-Oyster-2009" --strict --solution "optimization_problem_sets/03a_public_transit_shared_mobility/Fixed-Route-And-Demand-Responsive-Transit_TRC_2024/solutions/real/P0123-London-c2c-Oyster-2009/optimal_solution.json"
```

输入文件 SHA-256 为 `5995183f24d244437f21974cfcc57892a882d7e7ec251dcdb96a41ee4c9cc8b2`。
