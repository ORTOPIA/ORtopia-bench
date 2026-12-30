# P0482　联网车队的分布式管束预测控制

实例 `P0482-REAL45-R3`　|　逐项上下界

## 求解方法

将每辆车各时刻的控制量代入车队动力学，沿时间推进名义状态及误差管束，逐对检查跟车距离及控制限额，并按原权重累积控制费用。

## 结果

共 42 项，每项的结果顺序与实例输入一致。

答案文件为 `bounds.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0482 real "P0482-REAL45-R3" --strict --solution "optimization_problem_sets/03b_road_planning_vehicle_control/Distributed-Predictive-Control-And-Platoon-String-Stability_TRE_2025/solutions/real/P0482-REAL45-R3/bounds.json"
```

输入文件 SHA-256 为 `e693a74eb879696adc6fade0d4a3ea8c844320a66194a9ab12ac3ea6bef93ead`。
