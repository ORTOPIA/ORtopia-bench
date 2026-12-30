# P0522　有限库存与未知需求下的自适应定价

实例 `field_case_20261207`　|　参考解

## 求解方法

根据历史销售更新定价策略，按库存变化重放购买过程。报告给定策略的最坏遗憾上界。

## 结果

目标值为 564665021/2000000000。

答案文件为 `reference_solution.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0522 real "field_case_20261207" --strict --solution "optimization_problem_sets/08_finance_business/Dynamic-Pricing-Without-Knowing-Demand_OR(UTD-24)_2009/solutions/real/field_case_20261207/reference_solution.json"
```

输入文件 SHA-256 为 `8634a186a17606cbf6bb100065c400380d50cd89535947a6838fe504ce8f7a48`。
