# P0270　接驳车的班次、乘客匹配与站点时刻

实例 `P0270-SP-Westbound-shuttle`　|　最优解

## 求解方法

等权等待与乘车费用合并为目的到站时刻减期望时刻。逐站选择乘客，联合优化发到时刻、速度区间、周转、上下客及容量。对侧界允许去掉非选中时刻的大常数链接。最终解另行逐条重放全部链接与等待上界。

## 结果

目标值为 83273.0。

## 重新求解

在仓库根目录运行。默认读取所附决策作为初始方案，可用 --start 指定同一实例的其他初始方案。输出路径必须为新文件。需要安装 gurobipy。使用 Gurobi 时需有相应许可。

```sh
python "optimization_problem_sets/03a_public_transit_shared_mobility/Flexible-Shuttle-Bus-Scheduling_TRC_2022/solver_code/real/P0270-SP-Westbound-shuttle/optimize_real.py" "optimization_problem_sets/03a_public_transit_shared_mobility/Flexible-Shuttle-Bus-Scheduling_TRC_2022/data_instances/real/P0270-SP-Westbound-shuttle/instance.json" P0270-candidate.json
```

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0270 real "P0270-SP-Westbound-shuttle" --strict --solution "optimization_problem_sets/03a_public_transit_shared_mobility/Flexible-Shuttle-Bus-Scheduling_TRC_2022/solutions/real/P0270-SP-Westbound-shuttle/optimal_solution.json"
```

输入文件 SHA-256 为 `c15ccec040a76b78ad510e5ac62a2157cc71f24f4ae6ac79d3f2a5090948d57d`。
