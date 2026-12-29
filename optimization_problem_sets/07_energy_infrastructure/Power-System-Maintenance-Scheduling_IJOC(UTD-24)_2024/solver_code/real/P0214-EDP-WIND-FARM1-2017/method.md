# P0214　依据可靠性与费用记录安排电力设备维护

实例 `P0214-EDP-WIND-FARM1-2017`　|　最优解

## 求解方法

按每台首故障指示及是否延期将29天分组，逐组合乘回重数。18803929种禁排，剩余中最小期望加性成本45/13，84种排程达到。所有θ下界为0，空割池下可同时取到。

## 结果

目标值为 3.4615384615384617。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0214 real "P0214-EDP-WIND-FARM1-2017" --strict --solution "optimization_problem_sets/07_energy_infrastructure/Power-System-Maintenance-Scheduling_IJOC(UTD-24)_2024/solutions/real/P0214-EDP-WIND-FARM1-2017/optimal_solution.json"
```

输入文件 SHA-256 为 `948acb12548e270deba8faf47e4f77a1e066cd01c29fbb73eb4a31562c4611bb`。
