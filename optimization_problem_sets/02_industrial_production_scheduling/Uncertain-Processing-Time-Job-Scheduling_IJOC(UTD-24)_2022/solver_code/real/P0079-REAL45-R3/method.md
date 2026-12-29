# P0079　加工时间不确定时的机器指派与作业排程

实例 `P0079-REAL45-R3`　|　最优解

## 求解方法

逐项放松任务间的资源竞争得到完成时间下界，再检查同一个机器指派及顺序能否在各加工时间情景下达到相应目标。下界与可行排程值一致。

## 结果

目标值为 14865.0。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0079 real "P0079-REAL45-R3" --strict --solution "optimization_problem_sets/02_industrial_production_scheduling/Uncertain-Processing-Time-Job-Scheduling_IJOC(UTD-24)_2022/solutions/real/P0079-REAL45-R3/optimal_solution.json"
```

输入文件 SHA-256 为 `ae14963b28d154a2f620b2fa4087b03af6747b8e1e20b1c233e60a93f606ea2e`。
