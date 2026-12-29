# P0458　到达对象探测、接受与拒绝决策问题

实例 `uci_probing_20261208`　|　最优解

## 求解方法

从末期向前，逐状态比较探测、直接接受及拒绝的延续价值。探测后仅当揭示的收益覆盖保留资源的机会成本时接受。

## 结果

目标值为 1494.4783083542684。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0458 real "uci_probing_20261208" --strict --solution "optimization_problem_sets/12_general_optimization_network_modeling/Budget-Constrained-Online-Probing-And-Allocation_OR(UTD-24)_2021/solutions/real/uci_probing_20261208/optimal_solution.json"
```

输入文件 SHA-256 为 `109e49b725145302604b234da157219af67af7ed3d6f309391ff6b14364bf01b`。
