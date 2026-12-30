# P0535　单周期订货

实例 `P0535-FRN783-COUPLED-STORE-CALENDAR-v2`　|　逐项参考解

## 求解方法

逐门店、逐服务日按历史样本计算单周期订货分位数。订货完成后再调用留出需求分布，逐项重算期望费用。

## 结果

共 11790 项，每项的结果顺序与实例输入一致。

答案文件为 `reference_solution.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0535 real "P0535-FRN783-COUPLED-STORE-CALENDAR-v2" --strict --solution "optimization_problem_sets/01b_warehousing_supply_chain_planning/Data-Driven-Newsvendor_OR(UTD-24)_2015/solutions/real/P0535-FRN783-COUPLED-STORE-CALENDAR-v2/reference_solution.json"
```

输入文件 SHA-256 为 `4d3f0a60989cca7237ad498d74a2d37ed55ca6e6bd30b101b293e9362fc6099a`。
