# P0087　考虑手术时长不确定性的手术室与麻醉师安排

实例 `P0087-Seoul-Room-Scheduling`　|　最优解

## 求解方法

穷尽麻醉师、手术室和冲突次序，消除相同资源的重命名。先以总工时和最早完工作风险下界。其余次序以精确尾部线性规划求预约时间，等待与加班非负保证最早开工占优。

## 结果

目标值为 12701.799481084825。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0087 real "P0087-Seoul-Room-Scheduling" --strict --solution "optimization_problem_sets/09_healthcare/Risk-Aware-Operating-Room-Anesthesiologist-Scheduling_OR(UTD-24)_2025/solutions/real/P0087-Seoul-Room-Scheduling/optimal_solution.json"
```

输入文件 SHA-256 为 `b346aba5e3626409f0c9ad5c356dbffd191ac42f9cb066d61e094ac4efa57cda`。
