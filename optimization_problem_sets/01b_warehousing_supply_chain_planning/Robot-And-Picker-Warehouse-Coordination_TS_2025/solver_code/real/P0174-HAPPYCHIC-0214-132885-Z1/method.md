# P0174　机器人与拣货员协同完成仓库订单

实例 `P0174-HAPPYCHIC-0214-132885-Z1`　|　参考解

## 求解方法

保留订单与机器人指派，联合搜索拣货员工位和站内服务次序。按行驶、拣选和等待的先后关系恢复作业时间，取最晚返场时刻。 在独立的输出目录运行 refine_real.py，以已发布的方案为起点继续搜索。可用 SEARCH_SEED 指定随机种子。

## 结果

目标值为 118930.0。

答案文件为 `reference_solution.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0174 real "P0174-HAPPYCHIC-0214-132885-Z1" --strict --solution "optimization_problem_sets/01b_warehousing_supply_chain_planning/Robot-And-Picker-Warehouse-Coordination_TS_2025/solutions/real/P0174-HAPPYCHIC-0214-132885-Z1/reference_solution.json"
```

输入文件 SHA-256 为 `8f81f6356fff1eca0ddf2c40854298470c12d37397af8928a2242fee0f394760`。
