# P0080　提前取消与扰动发生后的飞机恢复安排

实例 `P0080-JETBLUE-FAA-20230111-0745`　|　最优解

## 求解方法

完整枚举可行飞机线路，分别计算 64 种第一阶段取消组合的扰动后最优恢复费用。概率加权后连同预取消成本比较，选择总费用最低者。

## 结果

目标值为 258.0。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0080 real "P0080-JETBLUE-FAA-20230111-0745" --strict --solution "optimization_problem_sets/05_aviation_rail_maritime_ports/Flight-Precancellation-And-Aircraft-Recovery_TRB_2025/solutions/real/P0080-JETBLUE-FAA-20230111-0745/optimal_solution.json"
```

输入文件 SHA-256 为 `cd79878c87e21ab9ba91a59568cac291f47786cf58a499701968395e43fd29c2`。
