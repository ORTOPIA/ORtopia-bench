# P0012　固定手术室与恢复室容量下的无等待手术安排

实例 `P0012-Ontario-one-recovery-pair`　|　最优解

## 求解方法

将手术开始时刻和恢复开始时刻配对，恢复从手术结束立即开始。扫描每个占用区间，分别核对手术室和恢复室的同时占用峰值，按给定容量和费用计价。最优性依据为该固定容量实例的原求解记录。

## 结果

目标值为 262776.0。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0012 real "P0012-Ontario-one-recovery-pair" --strict --solution "optimization_problem_sets/09_healthcare/Surgery-And-Recovery-Room-Scheduling_MSOM(UTD-24)_2022/solutions/real/P0012-Ontario-one-recovery-pair/optimal_solution.json"
```

输入文件 SHA-256 为 `4c7c1385b6b11bd14765f7d81776891370bffc3c85c289fa508fa48bd36deca1`。
