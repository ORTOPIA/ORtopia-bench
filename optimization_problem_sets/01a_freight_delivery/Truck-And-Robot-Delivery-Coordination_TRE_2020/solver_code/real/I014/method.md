# P0177　卡车与配送机器人的共同出发和会合安排

实例 `I014`　|　参考解

## 求解方法

按卡车访问集合组织路径递推，组合配送与飞行计划。核对候选方案在完整节点集上的覆盖、接续和目标值。

## 结果

目标值为 3201.4590403703046。

答案文件为 `reference_solution.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0177 real "I014" --strict --solution "optimization_problem_sets/01a_freight_delivery/Truck-And-Robot-Delivery-Coordination_TRE_2020/solutions/real/I014/reference_solution.json"
```

输入文件 SHA-256 为 `5bc6c47b651b08f1ec34407f5ce872766f42d4659b11d9c1bd886844a8f219fc`。
