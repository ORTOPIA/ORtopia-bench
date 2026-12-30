# P0476　公交车速控制

实例 `P0476-TriMet72-coupled-forecast-v2`　|　最优解

## 求解方法

沿线路递推车速、到站时刻与相关成本。按相同的整数缩放比较原始解和对偶界，两侧相等后还原单位。

## 结果

目标值为 -873019946725890248077122172294361263989206477759/9228375710965129911180322500000000000000000。

答案文件为 `optimal_solution.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0476 real "P0476-TriMet72-coupled-forecast-v2" --strict --solution "optimization_problem_sets/03b_road_planning_vehicle_control/Chance-Constrained-Public-Transport-Trajectory-Planning_TRB_2020/solutions/real/P0476-TriMet72-coupled-forecast-v2/optimal_solution.json"
```

输入文件 SHA-256 为 `69b08c70b92686071a46685cd7b1ec2e562f52fdcad74c3aebd0ba92c79d0cc1`。
