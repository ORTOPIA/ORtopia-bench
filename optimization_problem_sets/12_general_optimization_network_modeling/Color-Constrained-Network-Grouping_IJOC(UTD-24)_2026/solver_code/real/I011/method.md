# P0435　选择颜色不重复的连通群组及其边界

实例 `I011`　|　最优解

## 求解方法

由 BTS 2023 至 2024 年航班记录构图。求解器恢复全部顶点、连接与分块，在分块内搜索可行划分并用必要条件剪枝。模型脚本核对完整生成树，upperair.py 用核验生成的 receipt.json 复算上界。节点与决策数组采用无损压缩。

## 结果

目标值为 48。

答案文件为 `optimal_solution.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0435 real "I011" --strict --solution "optimization_problem_sets/12_general_optimization_network_modeling/Color-Constrained-Network-Grouping_IJOC(UTD-24)_2026/solutions/real/I011/optimal_solution.json"
```

输入文件 SHA-256 为 `cadb60ab605a40f695f237e64edfdb340c506142522eabf5ce5f1fbd727c2a9a`。
