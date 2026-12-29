# P0493　考虑交通与环境成本的快充设施选址

实例 `P0493-REAL45-R3`　|　最优解

## 求解方法

按选址重算交通流和快充需求，核对设施容量及环境费用。以完整部署方案与相同路网的全局证书确定目标区间。

本条复用输入完全一致的存档求解证据。当前检查重算已给方案的可行性和可核验的目标部分。

## 结果

目标值为 98.89712027802884。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0493 real "P0493-REAL45-R3" --strict --solution "optimization_problem_sets/07_energy_infrastructure/Stochastic-Electric-Vehicle-Fast-Charging-Facility-Deployment_TRE_2021/solutions/real/P0493-REAL45-R3/optimal_solution.json"
```

输入文件 SHA-256 为 `e9f9946b2d8080956f3b4c3e768cd7e75b0c65c8736c2b0cc7a69d40ea0d5aaf`。
