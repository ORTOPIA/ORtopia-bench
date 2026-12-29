# P0457　库存补货策略选择问题

实例 `field_case_20261207`　|　最优解

## 求解方法

给出完整可行策略和三条有理数路径的对手分布，全域上下界一致。

1. 两期都补到U，总成本期望为2(U−μ)，与需求分布无关。
2. 取a=U/(1+b)。首期以r=(U−μ)/(U−a)抽到a，否则抽到U。在a分支次期以a/U抽到U、否则为0，在U分支次期仍为U。这是均值μ的有理数鞅。
3. 在a分支任何次期库存y的期望成本均为(1−a/U)y+b(a/U)(U−y)=U−a。U分支次期成本至少0。首期所有允许库存x均高于a，故期望首期成本斜率r−b(1−r)<0，在U最小。下界与策略上界相等。

## 结果

目标值为 27.567213114754097。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0457 real "field_case_20261207" --strict --solution "optimization_problem_sets/01b_warehousing_supply_chain_planning/Martingale-Demand-Inventory-Replenishment_MOR_2022/solutions/real/field_case_20261207/optimal_solution.json"
```

输入文件 SHA-256 为 `8829caf808461458878f7e03f6bc2ead1fc50d00787365d7023d5d98ba7f58b1`。
