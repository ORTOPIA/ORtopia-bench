# P0041　卡车与无人机协同多点取送货安排

实例 `P0041-SP-Pickup-Delivery`　|　最优解

## 求解方法

按服务子集枚举所有可行飞行顺序，能耗依随身货重逐段累加。对两次同步间卡车服务子集用最短路动态规划，提前回收时按同步所需最短悬停计费。仅在求下界时忽略中间卡车载荷，发车总配送量不超过卡车容量加首飞载量上限。对各车服务集合做至多三组完整划分，原核验器重新检查载荷、回收和服务时序。

## 结果

目标值为 247.916。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0041 real "P0041-SP-Pickup-Delivery" --strict --solution "optimization_problem_sets/06_unmanned_aerial_vehicles/Truck-Drone-Multivisit-Pickup-Delivery_TRE_2023/solutions/real/P0041-SP-Pickup-Delivery/optimal_solution.json"
```

输入文件 SHA-256 为 `9213339c22b1733ed2905537da69a6605fd273428ef7e428eff5896a8b8a4223`。
