# P0072　卡车携带无人机的两级客户配送

实例 `P0072-Curitiba-two-airframes`　|　最优解

## 求解方法

对每个停靠点及可飞客户子集，枚举两条无人机服务链的所有划分。每次飞行均返回同一根节点，各链耗时是往返服务和，与链内次序无关，停靠时间取车与所有链用时最大值。按已服务集合和末个停靠点动态规划最短时间，逐一枚举两车的互补服务集合与设备分配。原核验器复算完整约束。

## 结果

目标值为 10966.0。

## 重新求解

在仓库根目录运行。默认读取所附决策作为初始方案，可用 --start 指定同一实例的其他初始方案。输出路径必须为新文件。需要安装 numpy。

```sh
python "optimization_problem_sets/06_unmanned_aerial_vehicles/Two-Echelon-Truck-Drone-Delivery_TRB_2023/solver_code/real/P0072-Curitiba-two-airframes/optimize_real.py" "optimization_problem_sets/06_unmanned_aerial_vehicles/Two-Echelon-Truck-Drone-Delivery_TRB_2023/data_instances/real/P0072-Curitiba-two-airframes/instance.json" P0072-candidate.json
```

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0072 real "P0072-Curitiba-two-airframes" --strict --solution "optimization_problem_sets/06_unmanned_aerial_vehicles/Two-Echelon-Truck-Drone-Delivery_TRB_2023/solutions/real/P0072-Curitiba-two-airframes/optimal_solution.json"
```

输入文件 SHA-256 为 `e31f67f5d41303facfe27a4c60c6b007f485863f8616e6545a37673e84032e49`。
