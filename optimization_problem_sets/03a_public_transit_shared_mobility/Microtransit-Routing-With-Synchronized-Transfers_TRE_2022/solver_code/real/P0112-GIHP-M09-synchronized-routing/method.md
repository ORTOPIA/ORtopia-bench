# P0112　允许途中同步换乘的乘客接送

实例 `P0112-GIHP-M09-synchronized-routing`　|　最优解

## 求解方法

所有弧时长为正，车辆路径及乘客路径不可能成环。按车辆流和乘客流联合分配，保留两车的停留区间重合、换乘条件、载重和出发时间。原时间和辅助变量由路径重建，原核验程序检查。

## 结果

目标值为 24635.0。

## 重新求解

在仓库根目录运行。默认读取所附决策作为初始方案，可用 --start 指定同一实例的其他初始方案。输出路径必须为新文件。需要安装 gurobipy。使用 Gurobi 时需有相应许可。

```sh
python "optimization_problem_sets/03a_public_transit_shared_mobility/Microtransit-Routing-With-Synchronized-Transfers_TRE_2022/solver_code/real/P0112-GIHP-M09-synchronized-routing/optimize_real.py" "optimization_problem_sets/03a_public_transit_shared_mobility/Microtransit-Routing-With-Synchronized-Transfers_TRE_2022/data_instances/real/P0112-GIHP-M09-synchronized-routing/instance.json" P0112-candidate.json
```

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0112 real "P0112-GIHP-M09-synchronized-routing" --strict --solution "optimization_problem_sets/03a_public_transit_shared_mobility/Microtransit-Routing-With-Synchronized-Transfers_TRE_2022/solutions/real/P0112-GIHP-M09-synchronized-routing/optimal_solution.json"
```

输入文件 SHA-256 为 `c02def4f987ef9c7b24c0fa0a28ba4141cf885cb38c7857de76c9fab3fbec336`。
