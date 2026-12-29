# P0009　飓风救援物资生产、配送与应急安排

实例 `P0009-REAL45-R3`　|　最优解

## 求解方法

按完整情景树建立混合整数规划，各节点追溯上期扩容与库存，保留实际条件概率。

## 结果

目标值为 41772.18495951393。

## 重新求解

在仓库根目录运行。默认读取所附决策作为初始方案，可用 --start 指定同一实例的其他初始方案。输出路径必须为新文件。需要安装 gurobipy。使用 Gurobi 时需有相应许可。

```sh
python "optimization_problem_sets/10_emergency_response/Hurricane-Relief-Supply-Planning_MSOM(UTD-24)_2026/solver_code/real/P0009-REAL45-R3/optimize_real.py" "optimization_problem_sets/10_emergency_response/Hurricane-Relief-Supply-Planning_MSOM(UTD-24)_2026/data_instances/real/P0009-REAL45-R3/instance.json" P0009-candidate.json
```

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0009 real "P0009-REAL45-R3" --strict --solution "optimization_problem_sets/10_emergency_response/Hurricane-Relief-Supply-Planning_MSOM(UTD-24)_2026/solutions/real/P0009-REAL45-R3/optimal_solution.json"
```

输入文件 SHA-256 为 `f0ac2398426aa982ef88382aae3f9951856a7f5aaddf641d13994e6d7e8e904a`。
