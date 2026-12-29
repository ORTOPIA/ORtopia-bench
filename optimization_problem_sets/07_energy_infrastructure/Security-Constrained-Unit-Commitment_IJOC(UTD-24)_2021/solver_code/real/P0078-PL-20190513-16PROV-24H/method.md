# P0078　电网调度中心的单日安全约束机组组合

实例 `P0078-PL-20190513-16PROV-24H`　|　最优解

## 求解方法

完整机组最小开停时间、备用、爬坡和分区平衡。按原电纳矩阵消去相角，迭代加入违反的单故障潮流，全部事故重放可行且松弛界闭合方可计最优。

## 结果

目标值为 10399075.509572027。

## 重新求解

在仓库根目录运行。默认读取所附决策作为初始方案，可用 --start 指定同一实例的其他初始方案。输出路径必须为新文件。需要安装 gurobipy, numpy。使用 Gurobi 时需有相应许可。

```sh
python "optimization_problem_sets/07_energy_infrastructure/Security-Constrained-Unit-Commitment_IJOC(UTD-24)_2021/solver_code/real/P0078-PL-20190513-16PROV-24H/optimize_real.py" "optimization_problem_sets/07_energy_infrastructure/Security-Constrained-Unit-Commitment_IJOC(UTD-24)_2021/data_instances/real/P0078-PL-20190513-16PROV-24H/instance.json" P0078-candidate.json
```

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0078 real "P0078-PL-20190513-16PROV-24H" --strict --solution "optimization_problem_sets/07_energy_infrastructure/Security-Constrained-Unit-Commitment_IJOC(UTD-24)_2021/solutions/real/P0078-PL-20190513-16PROV-24H/optimal_solution.json"
```

输入文件 SHA-256 为 `af1366cb66880f18cd2204b12700279637abb9c3218feebc6386d755222a6888`。
