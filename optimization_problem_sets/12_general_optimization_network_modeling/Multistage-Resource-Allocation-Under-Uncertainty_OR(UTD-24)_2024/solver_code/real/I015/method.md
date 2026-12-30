# P0082　随信息逐步揭示的分阶段资源决策

实例 `I015`　|　参考解

## 求解方法

固定跨日共享的初始调拨量，在每一天按行程先后重放单车和车桩余额。用局部调拨的损失变化更新整数分配，再核对 86 天的平均损失。解开 observations.zip 分卷后，将 ORTOPIA_EMPIRICAL_DIR 指向逐日事件与开局表所在目录。 在独立的输出目录运行 refine_real.py，以已发布的方案为起点继续搜索。可用 SEARCH_SEED 指定随机种子。

## 结果

目标值为 10791.39534883721。

答案文件为 `reference_solution.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0082 real "I015" --strict --solution "optimization_problem_sets/12_general_optimization_network_modeling/Multistage-Resource-Allocation-Under-Uncertainty_OR(UTD-24)_2024/solutions/real/I015/reference_solution.json"
```

输入文件 SHA-256 为 `6f7d56219da0e175b4daff674c637bbc5581137c76f8c044f1da95b160724b23`。
