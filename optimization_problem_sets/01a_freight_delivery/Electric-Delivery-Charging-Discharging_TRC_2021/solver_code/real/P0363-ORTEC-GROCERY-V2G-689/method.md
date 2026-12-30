# P0363　分时电价下的电动车配送与充放电安排

实例 `P0363-ORTEC-GROCERY-V2G-689`　|　参考解

## 求解方法

由车辆路径恢复到达时间、载荷与电量，再按时段交集和夜间补电价格计费。search363.py 用 OR-Tools 改善路线。若产生 best.txt，可将其交给 raw363.py 还原并复核方案。

## 结果

目标值为 118.05896660108225。

答案文件为 `reference_solution.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0363 real "P0363-ORTEC-GROCERY-V2G-689" --strict --solution "optimization_problem_sets/01a_freight_delivery/Electric-Delivery-Charging-Discharging_TRC_2021/solutions/real/P0363-ORTEC-GROCERY-V2G-689/reference_solution.json"
```

输入文件 SHA-256 为 `5fe157136799da8a01b7ab576a14d0a9383b40e958cb09def7b73d2eb9309d5b`。
