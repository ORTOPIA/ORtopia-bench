# P0516　需求截尾条件下的联合定价与订货

实例 `empirical_01`　|　最优解

## 求解方法

按可观察的截尾销量评价联合报价与订货策略，比较有理数近似决策与目标包围区间。保留库存截断下的可见信息限制。

## 结果

目标值为 966.0559960922026。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0516 real "empirical_01" --strict --solution "optimization_problem_sets/08_finance_business/Joint-Pricing-And-Inventory-With-Censored-Demand_MS(UTD-24)_2024/solutions/real/empirical_01/optimal_solution.json"
```

输入文件 SHA-256 为 `5dfdcae2d511aabaf6db8f51e29f41281e7b8c05ca3aaf61498fbcdafd473cdb`。
