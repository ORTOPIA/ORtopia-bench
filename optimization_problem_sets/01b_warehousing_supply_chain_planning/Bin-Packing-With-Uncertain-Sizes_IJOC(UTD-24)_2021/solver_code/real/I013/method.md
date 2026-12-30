# P0029　尺寸不确定时的开箱与物品分配

实例 `I013`　|　参考解

## 求解方法

以已核验的装箱方案为起点，选择一组箱子并重新优化其中的物品指派。逐箱复核各时段容量和允许超限次数，按启用箱数与异地复制量计费。 在独立的输出目录运行 refine_real.py，以已发布的方案为起点继续搜索。可用 SEARCH_SEED 指定随机种子。

## 结果

目标值为 5086.820497837838。

答案文件为 `reference_solution.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0029 real "I013" --strict --solution "optimization_problem_sets/01b_warehousing_supply_chain_planning/Bin-Packing-With-Uncertain-Sizes_IJOC(UTD-24)_2021/solutions/real/I013/reference_solution.json"
```

输入文件 SHA-256 为 `5bf6258845e0b35cb1a8b63ba9f35369d4f4b9e0f030ecb6b42cd63d2234c674`。
