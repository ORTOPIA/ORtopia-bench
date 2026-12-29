# P0025　多院区手术日麻醉医师常规与候召安排

实例 `P0025-REAL45-R3`　|　最优解

## 求解方法

先确定跨院区常规班和机动覆盖。按整组需求向量分配可用机动人员并计算最坏情景成本。独立的成本下界与该排班达到的最坏成本相等。

## 结果

目标值为 22285.0。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0025 real "P0025-REAL45-R3" --strict --solution "optimization_problem_sets/09_healthcare/Multi-Hospital-Anesthesiologist-Staffing_OR(UTD-24)_2026/solutions/real/P0025-REAL45-R3/optimal_solution.json"
```

输入文件 SHA-256 为 `b1dbfae59bd57f335b086822e9641078804a4236606713e9c2fb5ada637c8249`。
