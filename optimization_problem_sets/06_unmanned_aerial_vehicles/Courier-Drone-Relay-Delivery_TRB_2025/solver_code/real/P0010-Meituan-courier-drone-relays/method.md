# P0010　无人机与配送员接力的订单接收和运输安排

实例 `P0010-Meituan-courier-drone-relays`　|　最优解

## 求解方法

完整航次与交接选项的整数规划。正服务时长排除地面回路，以两个时间下界刻画起飞时刻取大，货物和无人机各限一次。

## 结果

目标值为 733.0。

## 重新求解

在仓库根目录运行。默认读取所附决策作为初始方案，可用 --start 指定同一实例的其他初始方案。输出路径必须为新文件。需要安装 gurobipy。使用 Gurobi 时需有相应许可。

```sh
python "optimization_problem_sets/06_unmanned_aerial_vehicles/Courier-Drone-Relay-Delivery_TRB_2025/solver_code/real/P0010-Meituan-courier-drone-relays/optimize_real.py" "optimization_problem_sets/06_unmanned_aerial_vehicles/Courier-Drone-Relay-Delivery_TRB_2025/data_instances/real/P0010-Meituan-courier-drone-relays/instance.json" P0010-candidate.json
```

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0010 real "P0010-Meituan-courier-drone-relays" --strict --solution "optimization_problem_sets/06_unmanned_aerial_vehicles/Courier-Drone-Relay-Delivery_TRB_2025/solutions/real/P0010-Meituan-courier-drone-relays/optimal_solution.json"
```

输入文件 SHA-256 为 `3b60de7a66fb3ea167da9064e1cbb0b0e37806036c00cedad7c1419e959d2e94`。
