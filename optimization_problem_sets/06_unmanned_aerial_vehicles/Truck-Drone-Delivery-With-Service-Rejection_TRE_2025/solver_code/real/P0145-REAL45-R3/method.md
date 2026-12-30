# P0145　固定需求下卡车搭载单架无人机的协同配送

实例 `P0145-REAL45-R3`　|　参考解

## 求解方法

联合变动卡车访问顺序与无人机起降组合，以退火搜索改善方案。逐段核验载荷、飞行、等待和拒单费用。 在独立的输出目录运行 refine_real.py，以已发布的方案为起点继续搜索。可用 SEARCH_SEED 指定随机种子。

## 结果

目标值为 3132843.0。

答案文件为 `reference_solution.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0145 real "P0145-REAL45-R3" --strict --solution "optimization_problem_sets/06_unmanned_aerial_vehicles/Truck-Drone-Delivery-With-Service-Rejection_TRE_2025/solutions/real/P0145-REAL45-R3/reference_solution.json"
```

输入文件 SHA-256 为 `8869bd7d08bdc951dc73453b157b6e6a77e0a6f9a2bc2e64851e918968ce33a8`。
