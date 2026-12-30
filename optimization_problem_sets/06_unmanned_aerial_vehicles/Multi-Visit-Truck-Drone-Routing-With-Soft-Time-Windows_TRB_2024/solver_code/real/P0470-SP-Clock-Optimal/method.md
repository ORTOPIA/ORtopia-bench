# P0470　卡车与无人机启用、配送路径及等待时间规划问题

实例 `P0470-SP-Clock-Optimal`　|　参考解

## 求解方法

按原式核对每辆车、每个节点在 12 个情景中的等待、起降和返场时间。回场迟到费按每分钟 3 美元计算。已知下界要求起降同步、架次顺序执行，因此完整模型只报告可行方案。

## 结果

目标值为 1966322779/7200000。

答案文件为 `reference_solution.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0470 real "P0470-SP-Clock-Optimal" --strict --solution "optimization_problem_sets/06_unmanned_aerial_vehicles/Multi-Visit-Truck-Drone-Routing-With-Soft-Time-Windows_TRB_2024/solutions/real/P0470-SP-Clock-Optimal/reference_solution.json"
```

输入文件 SHA-256 为 `ca891bb78fbc272c94129f83aaa99979cb89c7be510cfca084027a352580d797`。
