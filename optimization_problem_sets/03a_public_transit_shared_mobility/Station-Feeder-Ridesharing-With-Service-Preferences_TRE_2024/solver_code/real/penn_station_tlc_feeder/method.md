# P0081　按乘客服务偏好安排首公里拼车

实例 `penn_station_tlc_feeder`　|　最优解

## 求解方法

枚举所有容量允许的停靠序列。前推最早到站，后推最晚接客，每名乘客在车时间同时取下界。对客户子集保留最廉价排序，再以车型容量累积可配条件和覆盖等式求全局最优。

## 结果

目标值为 112760.18。

## 重新求解

在仓库根目录运行。默认读取所附决策作为初始方案，可用 --start 指定同一实例的其他初始方案。输出路径必须为新文件。需要安装 gurobipy。使用 Gurobi 时需有相应许可。

```sh
python "optimization_problem_sets/03a_public_transit_shared_mobility/Station-Feeder-Ridesharing-With-Service-Preferences_TRE_2024/solver_code/real/penn_station_tlc_feeder/optimize_real.py" "optimization_problem_sets/03a_public_transit_shared_mobility/Station-Feeder-Ridesharing-With-Service-Preferences_TRE_2024/data_instances/real/penn_station_tlc_feeder/instance.json" P0081-candidate.json
```

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0081 real "penn_station_tlc_feeder" --strict --solution "optimization_problem_sets/03a_public_transit_shared_mobility/Station-Feeder-Ridesharing-With-Service-Preferences_TRE_2024/solutions/real/penn_station_tlc_feeder/optimal_solution.json"
```

输入文件 SHA-256 为 `efdd1a5e46f11165e2cdf19e308c20b7c1e7df7ab0edbae1d084cc5444f26e51`。
