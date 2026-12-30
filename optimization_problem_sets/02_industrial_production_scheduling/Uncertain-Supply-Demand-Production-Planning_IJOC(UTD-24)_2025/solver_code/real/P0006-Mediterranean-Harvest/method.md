# P0006　产量选择影响供需分布的多工厂生产与销售安排

实例 `P0006-Mediterranean-Harvest`　|　最优解

## 求解方法

对各作物的两地区面积档位组合做分支搜索，按共享面积上限求连续面积分配。逐情景区分正常销售与折价销售，按对应的联合概率计算预期利润。

## 结果

目标值为 90102816798596311714676917073680791299904553476908059015200718458388247303427410615583433254210912025226664094079093/11900447374984411319322663362015206679195504426986660528062258386325535298198029679442976189362763437590。

答案文件为 `optimal_solution.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0006 real "P0006-Mediterranean-Harvest" --strict --solution "optimization_problem_sets/02_industrial_production_scheduling/Uncertain-Supply-Demand-Production-Planning_IJOC(UTD-24)_2025/solutions/real/P0006-Mediterranean-Harvest/optimal_solution.json"
```

输入文件 SHA-256 为 `21e9ef1c1e4345093f19ad611d7ee9d766ab68f158a3b85f0543b4f4f2fc14e5`。
