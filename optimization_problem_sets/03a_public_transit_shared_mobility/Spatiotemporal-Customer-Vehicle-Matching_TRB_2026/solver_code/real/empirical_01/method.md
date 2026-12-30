# P0500　客户与车辆的集单间隔和分区匹配半径

实例 `empirical_01`　|　条件结果

## 求解方法

按给定的求和上限解释计算匹配策略，并单列条件上下界。原式没有指定非整数上限的取整方式，因此没有无条件的标量目标值。

## 结果

条件上下界保存在答案的 conditional_bounds 字段。

答案文件为 `reference_solution.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0500 real "empirical_01" --strict --solution "optimization_problem_sets/03a_public_transit_shared_mobility/Spatiotemporal-Customer-Vehicle-Matching_TRB_2026/solutions/real/empirical_01/reference_solution.json"
```

输入文件 SHA-256 为 `d9a491f087e9e4fb8e4a0d5c19f4dd69bd7190bca23670ac1621e473dfd9768e`。
