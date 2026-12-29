# P0084　以正超额风险评分安排配送路线

实例 `P0084-REAL45-R3`　|　最优解

## 求解方法

对可行路线计算超额的正部，枚举放松车辆数限制后的覆盖方案得到下界。复核达到下界的路线所用车辆数仍在原限制内。

## 结果

目标值为 1989.65625。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0084 real "P0084-REAL45-R3" --strict --solution "optimization_problem_sets/01a_freight_delivery/Risk-Aware-Vehicle-Routing_MSOM(UTD-24)_2026/solutions/real/P0084-REAL45-R3/optimal_solution.json"
```

输入文件 SHA-256 为 `17a0e461d1630e965b315acdd8fe0ebf0cfd2bac740e359b14b1928f227720a6`。
