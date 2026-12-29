# P0533　固定投资组合的最坏风险价值

实例 `III-09`　|　最优解

## 求解方法

固定投资组合。将原分位点到目标分位点之间的质量向右搬到目标点，其运输成本最低。该积分在原分位点右侧严格递增，预算等号唯一根同时给上界与实现分布。

## 结果

目标值为 0.0031172725394931233。

## 重新求解

在仓库根目录运行。默认读取所附决策作为初始方案，可用 --start 指定同一实例的其他初始方案。输出路径必须为新文件。需要安装 scipy。

```sh
python "optimization_problem_sets/08_finance_business/Wasserstein-Worst-Case-Portfolio-VaR_MOR_2023/solver_code/real/III-09/optimize_real.py" "optimization_problem_sets/08_finance_business/Wasserstein-Worst-Case-Portfolio-VaR_MOR_2023/data_instances/real/III-09/instance.json" P0533-candidate.json
```

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0533 real "III-09" --strict --solution "optimization_problem_sets/08_finance_business/Wasserstein-Worst-Case-Portfolio-VaR_MOR_2023/solutions/real/III-09/optimal_solution.json"
```

输入文件 SHA-256 为 `3d53cf8b0b00965ce9b29a4f6dd9ff92db8f6741d99d53c93c8d5a4660a6ba7b`。
