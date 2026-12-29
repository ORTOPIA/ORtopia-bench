# P0536　手术时长未知时的预约排程

实例 `P0536-HANGU-UNIQUE-HALFDAY-13`　|　最优解

## 求解方法

用线性规划表示等待及空闲。相邻时点的空闲项相消，内部开始时刻的净系数为等待费，末端为两费之和，均为正，故最优解满足原递推等式。

## 结果

目标值为 81.28324591337119。

## 重新求解

在仓库根目录运行。默认读取所附决策作为初始方案，可用 --start 指定同一实例的其他初始方案。输出路径必须为新文件。需要安装 gurobipy。使用 Gurobi 时需有相应许可。

```sh
python "optimization_problem_sets/09_healthcare/Sampling-Based-Appointment-Scheduling_OR(UTD-24)_2012/solver_code/real/P0536-HANGU-UNIQUE-HALFDAY-13/optimize_real.py" "optimization_problem_sets/09_healthcare/Sampling-Based-Appointment-Scheduling_OR(UTD-24)_2012/data_instances/real/P0536-HANGU-UNIQUE-HALFDAY-13/instance.json" P0536-candidate.json
```

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0536 real "P0536-HANGU-UNIQUE-HALFDAY-13" --strict --solution "optimization_problem_sets/09_healthcare/Sampling-Based-Appointment-Scheduling_OR(UTD-24)_2012/solutions/real/P0536-HANGU-UNIQUE-HALFDAY-13/optimal_solution.json"
```

输入文件 SHA-256 为 `b1b8971aceb4bb03589d677ee5babc1767cfff39c3d147efd98e0c60d7f55206`。
