# P0414　选择设施容量、直接服务与配送路径

实例 `I002`　|　最优解

## 求解方法

all feasible ordered paths and exact anchored partition by route count

## 结果

目标值为 140121.0。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0414 real "I002" --strict --solution "optimization_problem_sets/01b_warehousing_supply_chain_planning/Facility-Or-Route-Service_TRB_2021/solutions/real/I002/optimal_solution.json"
```

输入文件 SHA-256 为 `54d6060e0fe57a20a3cb11fdd67473cfcfa7cf0ba02f03d77105e62b502a158e`。
