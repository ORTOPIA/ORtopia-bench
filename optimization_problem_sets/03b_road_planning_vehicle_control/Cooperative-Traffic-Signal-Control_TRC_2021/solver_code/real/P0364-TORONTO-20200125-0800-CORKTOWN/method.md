# P0364　在道路容量有限时协同控制各区域交通信号

实例 `P0364-TORONTO-20200125-0800-CORKTOWN`　|　参考解

## 求解方法

逐秒重建交通流并对两个区域的观测表联合退火搜索。

## 结果

目标值为 365/288。

答案文件为 `reference_solution.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0364 real "P0364-TORONTO-20200125-0800-CORKTOWN" --strict --solution "optimization_problem_sets/03b_road_planning_vehicle_control/Cooperative-Traffic-Signal-Control_TRC_2021/solutions/real/P0364-TORONTO-20200125-0800-CORKTOWN/reference_solution.json"
```

输入文件 SHA-256 为 `201013ad00d56a80b2806444a64477f6eb8d0549e36efdb9fbed3a9d54524d2b`。
