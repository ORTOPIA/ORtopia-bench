# P0531　有补货提前期的库存调节

实例 `III-07`　|　参考解

## 求解方法

在途库存位置的单侧反射策略与所有双向政策的条件边际费用下界。

## 结果

目标值为 78652462199/1000000。

答案文件为 `reference_solution.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0531 real "III-07" --strict --solution "optimization_problem_sets/01b_warehousing_supply_chain_planning/Brownian-Inventory-With-Positive-Lead-Time_MOR_2019/solutions/real/III-07/reference_solution.json"
```

输入文件 SHA-256 为 `0c83df9bc77842eb2407acb6c4404f6fbcb3e9c37ef5760f23dee83443464a54`。
