# P0538　状态不可见时的长期收益控制

实例 `IV-05`　|　最优解

## 求解方法

按隐状态的转移规律求平稳分布。对比不依赖未观察状态的行动在该分布上的长期收益，所给策略始终预测低状态。

## 结果

目标值为 0.5。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0538 real "IV-05" --strict --solution "optimization_problem_sets/12_general_optimization_network_modeling/Blind-Stochastic-Games_MOR_2026/solutions/real/IV-05/optimal_solution.json"
```

输入文件 SHA-256 为 `3f5f2476ac768d73fd29bc869f14b1f3698c92463419de88a19e7eee3ee88280`。
