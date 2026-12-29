# P0522　有限库存与未知需求下的自适应定价

实例 `field_case_20261207`　|　参考解

## 求解方法

在有货时固定报价 149 美分，售罄后停止。用泊松到达模型计算该策略的后悔值上界。所列数值为策略保证，未证明全局最优。

## 结果

参考值为 0.37636872129649623。该结果未作全局最优性声明。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0522 real "field_case_20261207" --strict --solution "optimization_problem_sets/08_finance_business/Dynamic-Pricing-Without-Knowing-Demand_OR(UTD-24)_2009/solutions/real/field_case_20261207/reference_solution.json"
```

输入文件 SHA-256 为 `3c5b245544b45f8ef5a08d6af31ff43061bacd75d9e291acb793f71addc672d9`。
