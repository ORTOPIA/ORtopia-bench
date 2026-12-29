# P0504　具有资源协作和多任务能力的加工网络调度

实例 `empirical_01`　|　最优解

## 求解方法

两个类型服务速率相同。耦合共同服务机会，任何政策下总人数和高成本类人数分别不小于各自单独全速非闲置队列。优先服务高成本类可同时达到两个下界。用空起点 M/M/1 在独立指数时刻的几何分布求折现值。

## 结果

目标值为 6.918431699466284。

## 重新求解

在仓库根目录运行。默认读取所附决策作为初始方案，可用 --start 指定同一实例的其他初始方案。输出路径必须为新文件。

```sh
python "optimization_problem_sets/12_general_optimization_network_modeling/Parallel-Processing-Network-Resource-Collaboration_StochSys_2021/solver_code/real/empirical_01/optimize_real.py" "optimization_problem_sets/12_general_optimization_network_modeling/Parallel-Processing-Network-Resource-Collaboration_StochSys_2021/data_instances/real/empirical_01/instance.json" P0504-candidate.json
```

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0504 real "empirical_01" --strict --solution "optimization_problem_sets/12_general_optimization_network_modeling/Parallel-Processing-Network-Resource-Collaboration_StochSys_2021/solutions/real/empirical_01/optimal_solution.json"
```

输入文件 SHA-256 为 `abc8579dfa1d37fccfac7cb4b5fa3666f8b2dec3f4e75e57cf6f4304d92ef2ba`。
