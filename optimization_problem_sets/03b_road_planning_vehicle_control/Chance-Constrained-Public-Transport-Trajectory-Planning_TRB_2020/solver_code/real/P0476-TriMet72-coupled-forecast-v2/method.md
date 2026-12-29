# P0476　公交车速控制

实例 `P0476-TriMet72-coupled-forecast-v2`　|　最优解

## 求解方法

沿线路递推车速、到站时刻与相关成本。按相同的整数缩放比较原始解和对偶界，两侧相等后还原单位。

本条复用输入完全一致的存档求解证据。当前检查重算已给方案的可行性和可核验的目标部分。

## 结果

目标值为 259.516736341。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0476 real "P0476-TriMet72-coupled-forecast-v2" --strict --solution "optimization_problem_sets/03b_road_planning_vehicle_control/Chance-Constrained-Public-Transport-Trajectory-Planning_TRB_2020/solutions/real/P0476-TriMet72-coupled-forecast-v2/optimal_solution.json"
```

输入文件 SHA-256 为 `95bdbdecc8810003521da54f708b476fe0c21f0c965c6e24682e3c981646dd5b`。
