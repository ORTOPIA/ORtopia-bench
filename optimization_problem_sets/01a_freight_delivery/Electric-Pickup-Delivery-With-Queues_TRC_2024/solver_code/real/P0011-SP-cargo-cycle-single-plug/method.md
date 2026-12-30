# P0011　考虑共用站点排队的电动车取送安排

实例 `P0011-SP-cargo-cycle-single-plug`　|　参考解

## 求解方法

沿两条车路恢复取送顺序、充电选择与车辆到达时刻。在共用服务台按先到先服务重排作业，逐弧复核载荷、电量、时间和行驶成本。

## 结果

目标值为 213433.0。

答案文件为 `reference_solution.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0011 real "P0011-SP-cargo-cycle-single-plug" --strict --solution "optimization_problem_sets/01a_freight_delivery/Electric-Pickup-Delivery-With-Queues_TRC_2024/solutions/real/P0011-SP-cargo-cycle-single-plug/reference_solution.json"
```

输入文件 SHA-256 为 `f47d7eeeba7e9708f4805389a71c389572dea24793a10230a94e9b39740191d8`。
