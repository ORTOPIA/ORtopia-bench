# P0193　共享私家车行程与专用车辆联合配送包裹

实例 `P0193-SP-Friday-co-delivery`　|　最优解

## 求解方法

枚举每名司机及专车所有时间窗允许的路线，携带全路线最早可出发时间与最迟可出发时间。按司机与乘客集剔除被支配次序，再联合求解司机和专车共用的整数组划分。

## 结果

目标值为 16209220.0。

## 重新求解

在仓库根目录运行。默认读取所附决策作为初始方案，可用 --start 指定同一实例的其他初始方案。输出路径必须为新文件。需要安装 gurobipy。使用 Gurobi 时需有相应许可。

```sh
python "optimization_problem_sets/01a_freight_delivery/Shared-Trip-Parcel-Delivery_TRE_2024/solver_code/real/P0193-SP-Friday-co-delivery/optimize_real.py" "optimization_problem_sets/01a_freight_delivery/Shared-Trip-Parcel-Delivery_TRE_2024/data_instances/real/P0193-SP-Friday-co-delivery/instance.json" P0193-candidate.json
```

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0193 real "P0193-SP-Friday-co-delivery" --strict --solution "optimization_problem_sets/01a_freight_delivery/Shared-Trip-Parcel-Delivery_TRE_2024/solutions/real/P0193-SP-Friday-co-delivery/optimal_solution.json"
```

输入文件 SHA-256 为 `a955e1a6ee4d94dffa07c372b00308ced002db89eff483fa6eb95765a0b2dff1`。
