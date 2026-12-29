# P0190　混合交通交叉口的信号与到达车道安排

实例 `P0190-CityArtery-Intersection`　|　最优解

## 求解方法

联合核对信号相位、进口车道选择与到达时刻。按冲突关系检查可通行窗口和相邻车辆时距，由完整通行安排计算目标。

本条复用输入完全一致的存档求解证据。当前检查重算已给方案的可行性和可核验的目标部分。

## 结果

目标值为 2406.681977117194。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0190 real "P0190-CityArtery-Intersection" --strict --solution "optimization_problem_sets/03b_road_planning_vehicle_control/Mixed-Traffic-Intersection-And-Lane-Coordination_TRC_2024/solutions/real/P0190-CityArtery-Intersection/optimal_solution.json"
```

输入文件 SHA-256 为 `3a09bbc6bea63198dc32e8d9f78b8aa43f59a5922adca933087e3d9c7784aaf1`。
