# P0348　按分时费用安排电动公交班次与满充

实例 `P0348-Goettingen-Saturday-Optimal`　|　最优解

## 求解方法

最密重叠时刻需要四车。通过二分图完美匹配的交替环筛去不可能接续，枚举所有可达班次与剩余电量状态，按小时精确累计补满成本。所有电价为正，同一行驶序列保留可用电量上界不劣，故覆盖原不等式的最优值。

## 结果

目标值为 1254.886319001782。

## 重新求解

在仓库根目录运行。默认读取所附决策作为初始方案，可用 --start 指定同一实例的其他初始方案。输出路径必须为新文件。需要安装 gurobipy, networkx。使用 Gurobi 时需有相应许可。

```sh
python "optimization_problem_sets/03a_public_transit_shared_mobility/Electric-Bus-Charging-Scheduling_TRE_2025/solver_code/real/P0348-Goettingen-Saturday-Optimal/optimize_real.py" "optimization_problem_sets/03a_public_transit_shared_mobility/Electric-Bus-Charging-Scheduling_TRE_2025/data_instances/real/P0348-Goettingen-Saturday-Optimal/instance.json" P0348-candidate.json
```

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0348 real "P0348-Goettingen-Saturday-Optimal" --strict --solution "optimization_problem_sets/03a_public_transit_shared_mobility/Electric-Bus-Charging-Scheduling_TRE_2025/solutions/real/P0348-Goettingen-Saturday-Optimal/optimal_solution.json"
```

输入文件 SHA-256 为 `b95b756d22f0818fec563670f21952b7fe4b6ca39acf70c2ffb2e054e0073382`。
