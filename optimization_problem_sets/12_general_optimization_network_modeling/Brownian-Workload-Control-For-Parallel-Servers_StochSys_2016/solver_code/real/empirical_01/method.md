# P0506　并行服务网络的布朗工作量反射控制

实例 `empirical_01`　|　参考解

## 求解方法

单独求解布朗工作量反射控制并验证反射策略。有限服务系统的策略范围更广，所列数值只作参考，布朗子问题的最优性不能外推到整个系统。

## 结果

目标值为 5.358587678718452。

答案文件为 `reference_solution.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0506 real "empirical_01" --strict --solution "optimization_problem_sets/12_general_optimization_network_modeling/Brownian-Workload-Control-For-Parallel-Servers_StochSys_2016/solutions/real/empirical_01/reference_solution.json"
```

输入文件 SHA-256 为 `7edaf42e5628dee039c7d575d71c4799ba7addc9cfa16124b97ba14d2d02c3b8`。
