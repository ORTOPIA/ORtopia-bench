# P0433　为每位客户恰好服务一次的配送路径选择

实例 `P0433-REAL45-R3`　|　最优解

## 求解方法

读取并校验全部登记线路，逐订单建立恰好覆盖一次的等式，保留每列原始行驶费用。

## 结果

目标值为 5425847.0。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0433 real "P0433-REAL45-R3" --strict --solution "optimization_problem_sets/01a_freight_delivery/Delivery-Route-Selection_IJOC(UTD-24)_2026/solutions/real/P0433-REAL45-R3/optimal_solution.json"
```

输入文件 SHA-256 为 `240973932fe156313b237ac9239d9ee8ff3d01640790dcf7da38c1d9ea4edc0b`。
