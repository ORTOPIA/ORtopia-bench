# P0191　允许灵活停靠的卡车多无人机配送

实例 `P0191-OLIST-SP-20180119-TRUCK-MULTIDRONE`　|　最优解

## 求解方法

以已服务集合、停靠点与两机到达时刻作动态规划。忽略续航和设备身份作为下界，枚举全部起降和服务次序。无续航窗时各项操作可尽早开始，保留到达及回收时刻的非支配向量。原候选另核全部续航与机号。

## 结果

目标值为 5392.0。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0191 real "P0191-OLIST-SP-20180119-TRUCK-MULTIDRONE" --strict --solution "optimization_problem_sets/06_unmanned_aerial_vehicles/Truck-Multi-Drone-Delivery_TRE_2022/solutions/real/P0191-OLIST-SP-20180119-TRUCK-MULTIDRONE/optimal_solution.json"
```

输入文件 SHA-256 为 `babe13b640e2a262efa7646551bf829189b4e20e77de2ab5f60f4e105a2eddf5`。
