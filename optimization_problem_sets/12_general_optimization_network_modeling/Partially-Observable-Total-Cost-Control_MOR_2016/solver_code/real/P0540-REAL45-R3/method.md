# P0540　部分可观测系统的到达成本控制

实例 `P0540-REAL45-R3`　|　最优解

## 求解方法

从终止条件向前，对每个可达反馈状态比较各动作的一步费用与条件延续费用。保存使成本最低的动作并沿观测历史核对。

## 结果

目标值为 378.3408074503409。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0540 real "P0540-REAL45-R3" --strict --solution "optimization_problem_sets/12_general_optimization_network_modeling/Partially-Observable-Total-Cost-Control_MOR_2016/solutions/real/P0540-REAL45-R3/optimal_solution.json"
```

输入文件 SHA-256 为 `fa202a93599c9df9f94ae0bc915bce0f078b3221a17bed323a13eef174a73651`。
