# P0461　幽灵厨房备餐排程与餐品配送规划问题

实例 `P0461-REAL45-R3`　|　上下界

## 求解方法

逐场景穷举发车次序及每车至多两单的组合。同厨师的最短备餐时间超过保鲜余量，备餐顺序与派发顺序一致。固定次序下取最早可用车辆、最早发车及保鲜范围内最早备餐。放松非预见性获得下界，候选按已揭示信息共享动作并单独重放。

## 结果

下界约为 5397127/12800，上界约为 676863/1600，相对界宽为 0.3282976%。端点以结果文件中的原始数值为准。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0461 real "P0461-REAL45-R3" --strict --solution "optimization_problem_sets/01a_freight_delivery/Ghost-Kitchen-Meal-Preparation-And-Delivery_TS_2025/solutions/real/P0461-REAL45-R3/bounds.json"
```

输入文件 SHA-256 为 `b028f537dc339b39b0c791116fdaef13f099b13cfa0b608a71147130d7526a6f`。
