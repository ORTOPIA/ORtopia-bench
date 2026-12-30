# P0197　利用固定参考区间评估有界作业方案

实例 `I013`　|　参考解

## 求解方法

随机连通块收缩与整块退火翻转。用全图多商品路径容量和分段端点的反向耦合给出连续域下界。 在独立的输出目录运行 refine_real.py，以已发布的方案为起点继续搜索。可用 SEARCH_SEED 指定随机种子。

## 结果

目标值为 -29905812455。

答案文件为 `reference_solution.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0197 real "I013" --strict --solution "optimization_problem_sets/12_general_optimization_network_modeling/Nonconvex-Quadratic-Planning_IJOC(UTD-24)_2026/solutions/real/I013/reference_solution.json"
```

输入文件 SHA-256 为 `f5b594c5f4bcdc6fc955b046cf27c1faea9fb9d40fadc6c46637fc37238e4c04`。
