# P0039　无人机配送

实例 `P0039-R2-ACT-RINGS`　|　逐项最优解

## 求解方法

逐市场解收益最大化问题。对各市场分别计算报价、服务决策和利润，在相同预算约束下与解析上界核对，按输入顺序保留结果。

## 结果

各分量保存在结果文件的 benchmark.value 中。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0039 real "P0039-R2-ACT-RINGS" --strict --solution "optimization_problem_sets/06_unmanned_aerial_vehicles/Retail-Drone-Delivery-Network_POM(UTD-24)_2020/solutions/real/P0039-R2-ACT-RINGS/optimal_solution.json"
```

输入文件 SHA-256 为 `06dbf4341e5b0127fd896d6f54578ea5b315abc7593e26be1fb0164cefcafecc`。
