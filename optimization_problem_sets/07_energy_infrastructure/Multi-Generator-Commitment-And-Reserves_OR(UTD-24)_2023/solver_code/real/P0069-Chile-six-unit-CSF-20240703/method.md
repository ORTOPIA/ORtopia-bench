# P0069　满足负荷及备用要求的发电机组运行安排

实例 `P0069-Chile-six-unit-CSF-20240703`　|　最优解

## 求解方法

将机组启停与连续出力联合求解。逐期验证发电平衡和备用，逐机核对相邻时段的运行限制，汇总费用并与同版全局下界比较。

本条复用输入完全一致的存档求解证据。当前检查重算已给方案的可行性和可核验的目标部分。

## 结果

目标值为 227000.7668927539。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0069 real "P0069-Chile-six-unit-CSF-20240703" --strict --solution "optimization_problem_sets/07_energy_infrastructure/Multi-Generator-Commitment-And-Reserves_OR(UTD-24)_2023/solutions/real/P0069-Chile-six-unit-CSF-20240703/optimal_solution.json"
```

输入文件 SHA-256 为 `79efb1138d6dbcf79220f8e8392c0c4095f275ee8b2161ae5b9ddfeef6cc301d`。
