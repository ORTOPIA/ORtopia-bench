# P0151　考虑车辆周转及候车队列的列车编组调度

实例 `P0151-DLR-BANK-LEWISHAM-2023`　|　最优解

## 求解方法

原目标为非负滞留乘次，完整服务且取到零，达到全局下界。

## 结果

目标值为 0.0。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0151 real "P0151-DLR-BANK-LEWISHAM-2023" --strict --solution "optimization_problem_sets/04_urban_rail_transit/Train-Platoon-And-Fleet-Scheduling_TRB_2024/solutions/real/P0151-DLR-BANK-LEWISHAM-2023/optimal_solution.json"
```

输入文件 SHA-256 为 `f706f29121671f8939bbb39431c500b02dbe009f989f9aacd2fc484078e81866`。
