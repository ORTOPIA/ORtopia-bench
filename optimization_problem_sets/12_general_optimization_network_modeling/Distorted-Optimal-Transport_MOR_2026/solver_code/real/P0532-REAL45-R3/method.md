# P0532　风险加权下的最优匹配

实例 `P0532-REAL45-R3`　|　最优解

## 求解方法

用统一分位数生成两个连续均匀边际。在切点两侧分别采用同向和逆向匹配，逐段计算和成本的扭曲积分并核对解析下界。

## 结果

目标值为 0.8619288125423016。

答案文件为 `optimal_solution.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0532 real "P0532-REAL45-R3" --strict --solution "optimization_problem_sets/12_general_optimization_network_modeling/Distorted-Optimal-Transport_MOR_2026/solutions/real/P0532-REAL45-R3/optimal_solution.json"
```

输入文件 SHA-256 为 `1fbeb5b71eff25115be57669488fecf6d05a4a9b4439742f119b92ee010e73da`。
