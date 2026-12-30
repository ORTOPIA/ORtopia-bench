# P0488　具有随机到货和销售流失的有限期库存订货问题

实例 `P0488-calvert-major-oak-2024`　|　上下界

## 求解方法

逐条需求路径的供给短缺下界与按实际到货后库存分组的末期条件优化。

## 结果

下界约为 68843751.01524，上界约为 68903375.27415。相对界宽约为 0.0865331%。完整精度见答案文件。

答案文件为 `bounds.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0488 real "P0488-calvert-major-oak-2024" --strict --solution "optimization_problem_sets/01b_warehousing_supply_chain_planning/Lost-Sales-Inventory-With-Uncertain-Supply_MS(UTD-24)_2024/solutions/real/P0488-calvert-major-oak-2024/bounds.json"
```

输入文件 SHA-256 为 `616cbc90d5f83c72552b5ae619eefe3042bff6cb0b559d3fd865888dea730355`。
