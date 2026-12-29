# P0210　单节点故障应急调度

实例 P0210-ERCO-20250617-PEAK　|　最优解

## 求解方法

保留全部 1,865 台机组、526 个故障情景及 75920 的负荷。正常出力满足总负荷和机组限额。逐个故障计算承担响应的机组能够补足的出力及剩余短缺，按原场景权重计入线性和二次缺供成本。

使用本题 solver_code/solver.py 的 clear_market 函数。按出力下限、内部解和上限划分机组，求解活跃约束对应的市场出清条件，以有理数核对原始可行性及最优性条件。结果包含正常出力、故障调整与短缺向量。精确目标值见结果文件的 benchmark.value，十进制近似为 1027516.4700970184。

## 重新求解和核验

在仓库根目录运行。需要 NumPy。

```sh
python "optimization_problem_sets/07_energy_infrastructure/Power-Dispatch-With-Outage-Recourse_OR(UTD-24)_2023/solver_code/solver.py" "optimization_problem_sets/07_energy_infrastructure/Power-Dispatch-With-Outage-Recourse_OR(UTD-24)_2023/data_instances/real/P0210-ERCO-20250617-PEAK/instance.json" P0210-candidate.json
python tools/evaluate_solution.py P0210 real "P0210-ERCO-20250617-PEAK" --strict --solution "optimization_problem_sets/07_energy_infrastructure/Power-Dispatch-With-Outage-Recourse_OR(UTD-24)_2023/solutions/real/P0210-ERCO-20250617-PEAK/optimal_solution.json"
```

输入文件 SHA-256 为 542856088c3cfaa85a04ba253154e79e7211bb9e4aae93d64390fc014d44b1e3。
