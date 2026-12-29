# P0279　利用公交车队线路与站点运输包裹

实例 `P0279-SP-metro-shared-freight`　|　最优解

## 求解方法

将线路和站点选择写成整数规划，保留原车队及线路限制。用 HiGHS 求解并对照可行方案及数值容差内闭合的全局界。

## 结果

目标值为 82.0。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0279 real "P0279-SP-metro-shared-freight" --strict --solution "optimization_problem_sets/01a_freight_delivery/Public-Transit-Parcel-Delivery_TRB_2023/solutions/real/P0279-SP-metro-shared-freight/optimal_solution.json"
```

输入文件 SHA-256 为 `c48e0b82614fad6dd142856bea9c0dd2a0aab1d63c23fb34bfa9720ad54b1c76`。
