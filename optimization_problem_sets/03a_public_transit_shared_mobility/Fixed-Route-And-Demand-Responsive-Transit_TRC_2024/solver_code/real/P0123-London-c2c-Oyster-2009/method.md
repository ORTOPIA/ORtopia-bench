# P0123　固定线路与需求响应交通协调安排

实例 `P0123-London-c2c-Oyster-2009`　|　最优解

## 求解方法

穷尽共享的停站和偏移组合。各组合保留五天的全部调度、模块转移、最早唯一可乘班次和运营费用，需求上限小于单模块容量，枚举比较所有最优值。

## 结果

目标值为 61.47。

答案文件为 `optimal_solution.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0123 real "P0123-London-c2c-Oyster-2009" --strict --solution "optimization_problem_sets/03a_public_transit_shared_mobility/Fixed-Route-And-Demand-Responsive-Transit_TRC_2024/solutions/real/P0123-London-c2c-Oyster-2009/optimal_solution.json"
```

输入文件 SHA-256 为 `30a35397207a63885a7dad5119862d5682b46c8c2dfcb5c077cf86f9bccb4358`。
