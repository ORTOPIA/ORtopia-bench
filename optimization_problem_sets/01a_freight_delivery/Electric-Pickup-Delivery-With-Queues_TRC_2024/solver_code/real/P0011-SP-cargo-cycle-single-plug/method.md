# P0011　考虑共用站点排队的电动车取送安排

实例 `P0011-SP-cargo-cycle-single-plug`　|　最优解

## 求解方法

放松同址等待冲突，按订单未取、在车、已送三种状态进行标号。相同状态、位置和充电次数下，仅剔除被更短距离、更少电耗和更早可用时间同时支配的路径。计入到终点的电量和时间，枚举车辆间所有订单和0至2次补能分配。候选另核原同址约束。

## 结果

目标值为 213433.0。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0011 real "P0011-SP-cargo-cycle-single-plug" --strict --solution "optimization_problem_sets/01a_freight_delivery/Electric-Pickup-Delivery-With-Queues_TRC_2024/solutions/real/P0011-SP-cargo-cycle-single-plug/optimal_solution.json"
```

输入文件 SHA-256 为 `f47d7eeeba7e9708f4805389a71c389572dea24793a10230a94e9b39740191d8`。
