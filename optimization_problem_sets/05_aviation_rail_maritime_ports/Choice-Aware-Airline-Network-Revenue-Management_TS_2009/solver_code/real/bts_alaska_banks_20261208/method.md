# P0450　航空公司座位估值与订票收益估计问题

实例 `bts_alaska_banks_20261208`　|　参考解

## 求解方法

按固定请求权重计算每期的产品选择和成交收益。逐期恢复剩余资源并核对所给策略的期望收益。

## 结果

目标值为 924022915.5222473。

答案文件为 `reference_solution.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0450 real "bts_alaska_banks_20261208" --strict --solution "optimization_problem_sets/05_aviation_rail_maritime_ports/Choice-Aware-Airline-Network-Revenue-Management_TS_2009/solutions/real/bts_alaska_banks_20261208/reference_solution.json"
```

输入文件 SHA-256 为 `61f70010fc70ca9add299c301718b54c5fcfa49157f702fca9f42a1b6b2edc30`。
