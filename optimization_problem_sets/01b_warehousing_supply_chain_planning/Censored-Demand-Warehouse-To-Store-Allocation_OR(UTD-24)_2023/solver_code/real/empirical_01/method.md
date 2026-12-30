# P0514　销量观测受限时从一个仓库向多店分货

实例 `empirical_01`　|　上下界

## 求解方法

按当日可见库存均摊仓库缺口，分段二次费用与连续分布精确积分。

## 结果

下界约为 728.2625489492，上界约为 729.5660911327。相对界宽约为 0.178674%。完整精度见答案文件。

答案文件为 `bounds.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0514 real "empirical_01" --strict --solution "optimization_problem_sets/01b_warehousing_supply_chain_planning/Censored-Demand-Warehouse-To-Store-Allocation_OR(UTD-24)_2023/solutions/real/empirical_01/bounds.json"
```

输入文件 SHA-256 为 `a22d3bed674d1ad36b02c32a3927487d373549a0fed1a27b8d28a1e464425d5e`。
