# P0145　固定需求下卡车搭载单架无人机的协同配送

实例 `P0145-REAL45-R3`　|　参考解

## 求解方法

完整卡车顺序、飞行中途停靠数、配送方式及拒单集联合邻域搜索。各订单分别取最低可能进站成本、最低双段飞行成本与拒单损失中的小者作为保守下界。

## 结果

参考值为 3140768.0。该结果未作全局最优性声明。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0145 real "P0145-REAL45-R3" --strict --solution "optimization_problem_sets/06_unmanned_aerial_vehicles/Truck-Drone-Delivery-With-Service-Rejection_TRE_2025/solutions/real/P0145-REAL45-R3/reference_solution.json"
```

输入文件 SHA-256 为 `8869bd7d08bdc951dc73453b157b6e6a77e0a6f9a2bc2e64851e918968ce33a8`。
