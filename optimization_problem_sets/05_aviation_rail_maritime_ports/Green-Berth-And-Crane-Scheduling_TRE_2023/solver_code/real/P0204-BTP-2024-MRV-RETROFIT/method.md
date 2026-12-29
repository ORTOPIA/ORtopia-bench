# P0204　泊位岸桥与船舶航速岸电安排

实例 `P0204-BTP-2024-MRV-RETROFIT`　|　最优解

## 求解方法

由最快可达与每小时最大工作量计算最早完工，扣除其他船的必付罚金，排除不可能改善现有方案的超晚离港时间。完整枚举可用小时和桥数，保留每档唯一与桥总量。忽略泊位冲突求下界，用恢复的实际泊位分配重放。完工不得早于最后使用小时的右端点。解析求严格凸航时并枚举所有岸电时长与港费折扣。

## 结果

目标值为 38834.66735873211。

## 重新求解

在仓库根目录运行。默认读取所附决策作为初始方案，可用 --start 指定同一实例的其他初始方案。输出路径必须为新文件。需要安装 gurobipy。使用 Gurobi 时需有相应许可。

```sh
python "optimization_problem_sets/05_aviation_rail_maritime_ports/Green-Berth-And-Crane-Scheduling_TRE_2023/solver_code/real/P0204-BTP-2024-MRV-RETROFIT/optimize_real.py" "optimization_problem_sets/05_aviation_rail_maritime_ports/Green-Berth-And-Crane-Scheduling_TRE_2023/data_instances/real/P0204-BTP-2024-MRV-RETROFIT/instance.json" P0204-candidate.json
```

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0204 real "P0204-BTP-2024-MRV-RETROFIT" --strict --solution "optimization_problem_sets/05_aviation_rail_maritime_ports/Green-Berth-And-Crane-Scheduling_TRE_2023/solutions/real/P0204-BTP-2024-MRV-RETROFIT/optimal_solution.json"
```

输入文件 SHA-256 为 `1f5219f901aeade9703eebd3ba540cff4616434e89c26da6c8bed8d172eae24f`。
