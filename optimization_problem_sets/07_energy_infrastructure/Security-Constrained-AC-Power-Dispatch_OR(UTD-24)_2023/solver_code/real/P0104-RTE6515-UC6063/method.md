# P0104　考虑设备故障响应的电网交流运行安排

实例 `P0104-RTE6515-UC6063`　|　参考解

## 求解方法

连续响应分段求导，逐故障联合搜索角度与电压偏移、无功校正和有功分配。

## 结果

目标值为 3205947.8852402787。

答案文件为 `reference_solution.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0104 real "P0104-RTE6515-UC6063" --strict --solution "optimization_problem_sets/07_energy_infrastructure/Security-Constrained-AC-Power-Dispatch_OR(UTD-24)_2023/solutions/real/P0104-RTE6515-UC6063/reference_solution.json"
```

输入文件 SHA-256 为 `52e4ea5de6bf8201a218f8974748da0e1920621356d1899b9df5568f3dac9714`。
