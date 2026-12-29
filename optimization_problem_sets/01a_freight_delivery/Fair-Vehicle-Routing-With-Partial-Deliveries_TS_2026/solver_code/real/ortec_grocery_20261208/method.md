# P0462　车辆路线选择与部分配送规划问题

实例 `ortec_grocery_20261208`　|　上下界

## 求解方法

按登记的同分布需求逐长度计算满足率上下界。对允许长度的所有路径用逐步扩展邻域的标签动态规划定价，排除邻域内重复，放松远距离重复。按每个终点扣除负化简费保证全域成立。整数阶段只选无重复客户的列，完整路线再做原满足率重放。

## 结果

下界约为 437073，上界约为 440882，相对界宽为 0.86394999%。端点以结果文件中的原始数值为准。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0462 real "ortec_grocery_20261208" --strict --solution "optimization_problem_sets/01a_freight_delivery/Fair-Vehicle-Routing-With-Partial-Deliveries_TS_2026/solutions/real/ortec_grocery_20261208/bounds.json"
```

输入文件 SHA-256 为 `eaf2a406550ef1327b46604e6bebac9fc3a790c3c5c2c49fbcaaf69fd0d2dbf6`。
