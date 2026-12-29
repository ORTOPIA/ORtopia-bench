# P0023　带到诊不确定性与等待承诺的预约安排

实例 `I011`　|　最优解

## 求解方法

联合选择患者次序和预约偏移。固定顺序后利用前一位完工时间递推每种允许到诊组合的等待与加班，对照等待承诺检查最坏情形。取可行排程的目标并和同一输入下的最优记录核对。

## 结果

目标值为 94.0。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0023 real "I011" --strict --solution "optimization_problem_sets/09_healthcare/Patient-Appointments-With-Waiting-Guarantees_MSOM(UTD-24)_2026/solutions/real/I011/optimal_solution.json"
```

输入文件 SHA-256 为 `b8c5ea29794d5fb7a27558de0f7e592f245278fe1acc4d6656f4c61284e52373`。
