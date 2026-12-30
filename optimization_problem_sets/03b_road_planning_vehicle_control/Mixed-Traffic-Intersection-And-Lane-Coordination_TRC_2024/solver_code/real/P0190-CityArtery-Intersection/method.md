# P0190　混合交通交叉口的信号与到达车道安排

实例 `P0190-CityArtery-Intersection`　|　上下界

## 求解方法

联合核对信号相位、进口车道选择与到达时刻。按冲突关系检查可通行窗口和相邻车辆时距，由完整通行安排计算目标。

## 结果

下界约为 2512.681977115，上界约为 2512.681977117。相对界宽约为 7.41837e-11%。完整精度见答案文件。

答案文件为 `bounds.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0190 real "P0190-CityArtery-Intersection" --strict --solution "optimization_problem_sets/03b_road_planning_vehicle_control/Mixed-Traffic-Intersection-And-Lane-Coordination_TRC_2024/solutions/real/P0190-CityArtery-Intersection/bounds.json"
```

输入文件 SHA-256 为 `3ae1b2b30c1eea49e7576f3fe33317a200e82237c1baf22bc75edf9a47516d92`。
