# P0412　多需求场景共用的列车运行图与乘客流转

实例 `P0412-Waterloo-Bank-Peak`　|　最优解

## 求解方法

用发车数、末班时刻和两类客流剩余队列作状态，在所有允许间隔上递推。以整数计费用前缀和累积等车成本，遍历允许的全部末班时刻并对期末滞留另计。

## 结果

目标值为 6728.260000000001。

## 重新求解

在仓库根目录运行。默认读取所附决策作为初始方案，可用 --start 指定同一实例的其他初始方案。输出路径必须为新文件。

```sh
python "optimization_problem_sets/04_urban_rail_transit/Passenger-Demand-Rail-Timetabling_TRB_2021/solver_code/real/P0412-Waterloo-Bank-Peak/optimize_real.py" "optimization_problem_sets/04_urban_rail_transit/Passenger-Demand-Rail-Timetabling_TRB_2021/data_instances/real/P0412-Waterloo-Bank-Peak/instance.json" P0412-candidate.json
```

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0412 real "P0412-Waterloo-Bank-Peak" --strict --solution "optimization_problem_sets/04_urban_rail_transit/Passenger-Demand-Rail-Timetabling_TRB_2021/solutions/real/P0412-Waterloo-Bank-Peak/optimal_solution.json"
```

输入文件 SHA-256 为 `03e2446d183588dee0a8dba6d78d72768e71612c7a839454b24316f98a739dd3`。
