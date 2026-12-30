# P0039　无人机配送

实例 `P0039-R2-ACT-RINGS`　|　逐项最优解

## 求解方法

逐市场解收益最大化问题。对各市场分别计算报价、服务决策和利润，在相同预算约束下与解析上界核对，按输入顺序保留结果。

## 结果

共 11941 项，每项的结果顺序与实例输入一致。

答案文件为 `optimal_solution.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0039 real "P0039-R2-ACT-RINGS" --strict --solution "optimization_problem_sets/06_unmanned_aerial_vehicles/Retail-Drone-Delivery-Network_POM(UTD-24)_2020/solutions/real/P0039-R2-ACT-RINGS/optimal_solution.json"
```

输入文件 SHA-256 为 `d1b5eb427dba76d1a88b2bd4c6193ce9bd33283b950e228423f40c0ac5194d62`。
