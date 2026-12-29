# P0427　用共享代表场景拟合分组观测

实例 `I012`　|　最优解

## 求解方法

以共享代表场景为递推决策，累计各组观测的拟合损失。对照同版 Bellman 状态表及其最优决策恢复目标。

本条复用输入完全一致的存档求解证据。当前检查重算已给方案的可行性和可核验的目标部分。

## 结果

目标值为 996177016284.6737。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0427 real "I012" --strict --solution "optimization_problem_sets/12_general_optimization_network_modeling/Representative-Scenario-Selection_MSOM(UTD-24)_2025/solutions/real/I012/optimal_solution.json"
```

输入文件 SHA-256 为 `a7c734df1b9328c83b079779ef0e78b4297c9224e54959159d63e4398895131a`。
