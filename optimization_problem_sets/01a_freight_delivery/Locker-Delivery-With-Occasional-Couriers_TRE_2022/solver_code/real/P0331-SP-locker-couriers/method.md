# P0331　统筹包裹柜补给、上门配送与顺路配送员

实例 `P0331-SP-locker-couriers`　|　上下界

## 求解方法

容量为3，每个家庭至少需要一单位。枚举每个基地所有容量可行的家庭子集，逐种访问次序求最低费用。柜补给同样枚举非空子集及其最短环。以集合划分同时选择全部配送、取货报价和补给路线，按柜联立货量与干线载量。

## 结果

下界约为 61091473.979167，上界约为 61211728，相对界宽为 0.19645585%。端点以结果文件中的原始数值为准。

## 重新求解

在仓库根目录运行。默认读取所附决策作为初始方案，可用 --start 指定同一实例的其他初始方案。输出路径必须为新文件。需要安装 gurobipy。使用 Gurobi 时需有相应许可。

```sh
python "optimization_problem_sets/01a_freight_delivery/Locker-Delivery-With-Occasional-Couriers_TRE_2022/solver_code/real/P0331-SP-locker-couriers/optimize_real.py" "optimization_problem_sets/01a_freight_delivery/Locker-Delivery-With-Occasional-Couriers_TRE_2022/data_instances/real/P0331-SP-locker-couriers/instance.json" P0331-candidate.json
```

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0331 real "P0331-SP-locker-couriers" --strict --solution "optimization_problem_sets/01a_freight_delivery/Locker-Delivery-With-Occasional-Couriers_TRE_2022/solutions/real/P0331-SP-locker-couriers/bounds.json"
```

输入文件 SHA-256 为 `0c1da8fd7a3a329d67f1bc0bfce159c1679491d7092af2287babdc02b1b941f7`。
