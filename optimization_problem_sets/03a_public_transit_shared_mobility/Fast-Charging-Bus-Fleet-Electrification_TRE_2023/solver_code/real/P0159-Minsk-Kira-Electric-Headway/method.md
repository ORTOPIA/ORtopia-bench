# P0159　公交车队与快速充电设施联合配置

实例 `P0159-Minsk-Kira-Electric-Headway`　|　最优解

## 求解方法

对备选充电位置和车队配置联合计价。逐班检查车辆接续、行驶耗电与快速充电可用性，核对可实现的收益与归档上界。

本条复用输入完全一致的存档求解证据。当前检查重算已给方案的可行性和可核验的目标部分。

## 结果

目标值为 1574.0944444444444。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0159 real "P0159-Minsk-Kira-Electric-Headway" --strict --solution "optimization_problem_sets/03a_public_transit_shared_mobility/Fast-Charging-Bus-Fleet-Electrification_TRE_2023/solutions/real/P0159-Minsk-Kira-Electric-Headway/optimal_solution.json"
```

输入文件 SHA-256 为 `63d993aa658e512cc6cd5a97f1613a8bea1d17579462b79b500b29beabb66a09`。
