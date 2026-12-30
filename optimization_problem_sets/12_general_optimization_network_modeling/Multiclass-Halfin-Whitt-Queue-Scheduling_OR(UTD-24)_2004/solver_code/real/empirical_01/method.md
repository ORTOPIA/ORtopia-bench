# P0507　多类队列在多服务器重负荷条件下的调度

实例 `empirical_01`　|　参考解

## 求解方法

按有限系统的事件时钟核验策略，另在扩散近似下比较等待份额的两个端点。两种计算分列，基准采用有限系统结果。

## 结果

目标值为 37.10024885009。

答案文件为 `reference_solution.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0507 real "empirical_01" --strict --solution "optimization_problem_sets/12_general_optimization_network_modeling/Multiclass-Halfin-Whitt-Queue-Scheduling_OR(UTD-24)_2004/solutions/real/empirical_01/reference_solution.json"
```

输入文件 SHA-256 为 `7bc832d96ca5a1cd638329b3d50a5f9344540d1a2fddf20760a46ff1eeb4665e`。
