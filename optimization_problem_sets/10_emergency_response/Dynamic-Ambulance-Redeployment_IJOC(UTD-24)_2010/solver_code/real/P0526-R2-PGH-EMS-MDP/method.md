# P0526　救护车驻点

实例 `P0526-R2-PGH-EMS-MDP`　|　参考解

## 求解方法

按原始事件时钟与车队状态模拟调度，在多组随机种子上局部修改驻点选择。以登记种子的初态样本均值作为参考值。 在独立的输出目录运行 refine_real.py，以已发布的方案为起点继续搜索。可用 SEARCH_SEED 指定随机种子。

## 结果

目标值为 6.870996799907586。

答案文件为 `reference_solution.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0526 real "P0526-R2-PGH-EMS-MDP" --strict --solution "optimization_problem_sets/10_emergency_response/Dynamic-Ambulance-Redeployment_IJOC(UTD-24)_2010/solutions/real/P0526-R2-PGH-EMS-MDP/reference_solution.json"
```

输入文件 SHA-256 为 `7c0b09596b592dd41c3a9d326fef734a136c163da80926f0900b179c0faedf25`。
