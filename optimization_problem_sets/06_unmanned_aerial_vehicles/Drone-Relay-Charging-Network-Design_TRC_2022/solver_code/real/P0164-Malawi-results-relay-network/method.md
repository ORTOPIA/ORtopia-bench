# P0164　无人机中继充电网络

实例 `P0164-Malawi-results-relay-network`　|　最优解

## 求解方法

用覆盖松弛为中继充电设施给出下界。将选址恢复成原弧网络上的逐段飞行路径，检查续航和访问，原可行成本达到松弛界。

## 结果

目标值为 2292492.0。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0164 real "P0164-Malawi-results-relay-network" --strict --solution "optimization_problem_sets/06_unmanned_aerial_vehicles/Drone-Relay-Charging-Network-Design_TRC_2022/solutions/real/P0164-Malawi-results-relay-network/optimal_solution.json"
```

输入文件 SHA-256 为 `b85e0f5b9f7cce246d6a9e3c0901187200fee3984f3a9e23a8e1f9e2404f8761`。
