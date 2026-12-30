# P0481　电动公交车队的两阶段排班与充电调度

实例 `P0481-BOGOTA-ESCRITORIO-20220328`　|　参考解

## 求解方法

以给定班次链求解充电安排并核对所需车辆数。该值对应可行车队规模，联合排班与充电的全局最优性仍待证明。

## 结果

目标值为 395。

答案文件为 `reference_solution.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0481 real "P0481-BOGOTA-ESCRITORIO-20220328" --strict --solution "optimization_problem_sets/03a_public_transit_shared_mobility/Electric-Bus-Charging-And-Power-Flexibility_TRE_2025/solutions/real/P0481-BOGOTA-ESCRITORIO-20220328/reference_solution.json"
```

输入文件 SHA-256 为 `db1e8fa48d13f3d966db38f8d408bb13cc3a0adfd0d084ac71e40c823ca180d9`。
