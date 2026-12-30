# P0025　多院区手术日麻醉医师常规与候召安排

实例 `P0025-REAL45-R3`　|　最优解

## 求解方法

先确定常规与候召排班，再按需求向量配置机动人员。逐情景检查资质与资源冲突，比较可行排班的最坏成本。

## 结果

目标值为 22285。

答案文件为 `optimal_solution.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0025 real "P0025-REAL45-R3" --strict --solution "optimization_problem_sets/09_healthcare/Multi-Hospital-Anesthesiologist-Staffing_OR(UTD-24)_2026/solutions/real/P0025-REAL45-R3/optimal_solution.json"
```

输入文件 SHA-256 为 `52412b2b63a176445c958ebdf39be31eac1110dbd295f507d7593137c88bd3cb`。
