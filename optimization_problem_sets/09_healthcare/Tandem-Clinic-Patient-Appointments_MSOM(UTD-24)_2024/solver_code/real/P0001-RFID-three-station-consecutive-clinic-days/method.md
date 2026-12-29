# P0001　多站点诊疗中的患者预约与服务时间安排

实例 `P0001-RFID-three-station-consecutive-clinic-days`　|　最优解

## 求解方法

精确最大值约束分别表达患者到达及服务台释放，保留实际服务开始时刻和跨站成本。

## 结果

目标值为 2278.6318053259874。

## 重新求解

在仓库根目录运行。默认读取所附决策作为初始方案，可用 --start 指定同一实例的其他初始方案。输出路径必须为新文件。需要安装 gurobipy。使用 Gurobi 时需有相应许可。

```sh
python "optimization_problem_sets/09_healthcare/Tandem-Clinic-Patient-Appointments_MSOM(UTD-24)_2024/solver_code/real/P0001-RFID-three-station-consecutive-clinic-days/optimize_real.py" "optimization_problem_sets/09_healthcare/Tandem-Clinic-Patient-Appointments_MSOM(UTD-24)_2024/data_instances/real/P0001-RFID-three-station-consecutive-clinic-days/instance.json" P0001-candidate.json
```

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0001 real "P0001-RFID-three-station-consecutive-clinic-days" --strict --solution "optimization_problem_sets/09_healthcare/Tandem-Clinic-Patient-Appointments_MSOM(UTD-24)_2024/solutions/real/P0001-RFID-three-station-consecutive-clinic-days/optimal_solution.json"
```

输入文件 SHA-256 为 `a5cfbccbab3f304ef4998550eec469a541e290aed1cd2faad3df8a18dd59774b`。
