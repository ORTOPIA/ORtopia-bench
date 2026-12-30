# P0019　乘客耐心尚未揭示时的实时网约车推荐

实例 `P0019-REAL45-R3`　|　参考解

## 求解方法

从各类乘客和司机的独立事件时钟重放供需过程。每次只使用截至当前的可见历史生成推荐，并分别核算各条样本路径。

## 结果

各项结果保存在答案文件的 benchmark.value 字段。

答案文件为 `reference_solution.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0019 real "P0019-REAL45-R3" --strict --solution "optimization_problem_sets/03a_public_transit_shared_mobility/Real-Time-Ride-Sharing-Matching_StochSys_2020/solutions/real/P0019-REAL45-R3/reference_solution.json"
```

输入文件 SHA-256 为 `024e0fb3fb5927224239602fc01b3d035c832b8e4a7421857b13d69409995778`。
