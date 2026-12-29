# P0482　联网车队的分布式管束预测控制

实例 `P0482-REAL45-R3`　|　参考解

## 求解方法

将每辆车各时刻的控制量代入车队动力学，沿时间推进名义状态及误差管束，逐对检查跟车距离及控制限额，并按原权重累积控制费用。

## 结果

参考值为 13533.686095628658。该结果未作全局最优性声明。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0482 real "P0482-REAL45-R3" --strict --solution "optimization_problem_sets/03b_road_planning_vehicle_control/Distributed-Predictive-Control-And-Platoon-String-Stability_TRE_2025/solutions/real/P0482-REAL45-R3/reference_solution.json"
```

输入文件 SHA-256 为 `6256ec68842e5f9dc002ef838b2ad395057ef6245d62f95be621f62aab8525a5`。
