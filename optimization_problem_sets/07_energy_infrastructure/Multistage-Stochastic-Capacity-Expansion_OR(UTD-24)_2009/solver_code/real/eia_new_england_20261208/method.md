# P0520　多阶段不确定需求下的容量扩建决策

实例 `eia_new_england_20261208`　|　最优解

## 求解方法

从末期需求情景向根节点递推，以已有容量为状态。逐节点比较扩容费用和条件期望后续费用，共享同一历史的决策保持一致。

## 结果

目标值为 75616553024.0。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0520 real "eia_new_england_20261208" --strict --solution "optimization_problem_sets/07_energy_infrastructure/Multistage-Stochastic-Capacity-Expansion_OR(UTD-24)_2009/solutions/real/eia_new_england_20261208/optimal_solution.json"
```

输入文件 SHA-256 为 `94c1a475d5e07c968833bf372e1451dba4a0f3df364d14d076eba29b8a1ff016`。
