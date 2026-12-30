# P0046　机场容量限制下的飞机路径恢复与航班取消

实例 `I012`　|　最优解

## 求解方法

以航班为节点连接可行的飞机接续。对恢复后的飞机路径逐段检查时序和机场容量，将航班调整成本与同一输入上记录的全局最优值比较。

## 结果

目标值为 218。

答案文件为 `optimal_solution.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0046 real "I012" --strict --solution "optimization_problem_sets/05_aviation_rail_maritime_ports/Disrupted-Flight-And-Aircraft-Recovery_TRB_2018/solutions/real/I012/optimal_solution.json"
```

输入文件 SHA-256 为 `ee38baa2cfb4e74a81735c2b2e012bd022c7586e2fb7a2dd1fa1884cd3dd42db`。
