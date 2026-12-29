# P0429　选择交通路段与节点改善以提高可达性

实例 `I016`　|　最优解

## 求解方法

枚举所有预算内建设子集。信号预算至多容纳一处防护，穷尽每种可影响通行的防护位置。逐弧增量更新完整路网精确最短路，按整数时标比较目标，最优方案逐起点重新寻路。

## 结果

目标值为 9398926.467498062。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0429 real "I016" --strict --solution "optimization_problem_sets/03b_road_planning_vehicle_control/Cycling-Network-Accessibility-Design_MSOM(UTD-24)_2025/solutions/real/I016/optimal_solution.json"
```

输入文件 SHA-256 为 `8f83209611f584b10193e2f085fadb23bd8664b5343876efed455970f0fda014`。
