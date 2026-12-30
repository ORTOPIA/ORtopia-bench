# P0159　公交车队与快速充电设施联合配置

实例 `P0159-Minsk-Kira-Electric-Headway`　|　最优解

## 求解方法

把车辆、接续、线路及变压器约束组成整数规划，按原列名还原解向量，并用有理数逐行核对系数和活动量。

## 结果

目标值为 2065.0646825396825。

答案文件为 `optimal_solution.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0159 real "P0159-Minsk-Kira-Electric-Headway" --strict --solution "optimization_problem_sets/03a_public_transit_shared_mobility/Fast-Charging-Bus-Fleet-Electrification_TRE_2023/solutions/real/P0159-Minsk-Kira-Electric-Headway/optimal_solution.json"
```

输入文件 SHA-256 为 `e01d37c736ee012a9068240ae723cf7c41112651eb58cfee317c31800df7512b`。
