# P0453　资源分配与各期行动安排问题

实例 `P0453-Google-Borg-first-hour-joint-admission`　|　最优解

## 求解方法

将两个边际效用按递减顺序分成两段，在所有到达时刻联立共享容量。按有理数逐列补偿对偶约化成本。

## 结果

目标值为 6.115251026644016。

## 重新求解

在仓库根目录运行。默认读取所附决策作为初始方案，可用 --start 指定同一实例的其他初始方案。输出路径必须为新文件。需要安装 gurobipy。使用 Gurobi 时需有相应许可。

```sh
python "optimization_problem_sets/12_general_optimization_network_modeling/Finite-Horizon-Resource-Budget-Allocation_MS(UTD-24)_2025/solver_code/real/P0453-Google-Borg-first-hour-joint-admission/optimize_real.py" "optimization_problem_sets/12_general_optimization_network_modeling/Finite-Horizon-Resource-Budget-Allocation_MS(UTD-24)_2025/data_instances/real/P0453-Google-Borg-first-hour-joint-admission/instance.json" P0453-candidate.json
```

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0453 real "P0453-Google-Borg-first-hour-joint-admission" --strict --solution "optimization_problem_sets/12_general_optimization_network_modeling/Finite-Horizon-Resource-Budget-Allocation_MS(UTD-24)_2025/solutions/real/P0453-Google-Borg-first-hour-joint-admission/optimal_solution.json"
```

输入文件 SHA-256 为 `9527908cd7f616f42d359170dc30789bdea90e0805d4f6f5aad513014744a088`。
