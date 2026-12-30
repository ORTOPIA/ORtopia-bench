# P0527　流动维修车的实时派遣

实例 `III-03`　|　参考解

## 求解方法

新任务独立位置给出的平均直达时间，加上不可抢占现场服务的到达前剩余时间。按前 n 次到达应用补偿公式，覆盖非平稳策略。

## 结果

目标值为 0.39521911409090577。

答案文件为 `reference_solution.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0527 real "III-03" --strict --solution "optimization_problem_sets/01a_freight_delivery/Dynamic-Euclidean-Repairperson-Routing_OR(UTD-24)_1991/solutions/real/III-03/reference_solution.json"
```

输入文件 SHA-256 为 `eca76906ce6ebf308b5ac6a592c19271ddc36912d454433f3f962639cbb5ff50`。
