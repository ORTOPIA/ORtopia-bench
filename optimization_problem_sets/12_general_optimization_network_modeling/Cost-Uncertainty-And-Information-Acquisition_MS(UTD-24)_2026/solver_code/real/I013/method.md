# P0044　费用不确定时的事先行动与信息获取安排

实例 `I013`　|　参考解

## 求解方法

对给定探测方案恢复可观察信息下的仿射响应，逐端点检查支撑对偶和单纯形约束，计算最坏成本。

## 结果

目标值为 50.2906083562998。

答案文件为 `reference_solution.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0044 real "I013" --strict --solution "optimization_problem_sets/12_general_optimization_network_modeling/Cost-Uncertainty-And-Information-Acquisition_MS(UTD-24)_2026/solutions/real/I013/reference_solution.json"
```

输入文件 SHA-256 为 `16a24250baeef7569ba5a24834dbb7129a87a0541eb52bc698260d57cf2e0ac0`。
