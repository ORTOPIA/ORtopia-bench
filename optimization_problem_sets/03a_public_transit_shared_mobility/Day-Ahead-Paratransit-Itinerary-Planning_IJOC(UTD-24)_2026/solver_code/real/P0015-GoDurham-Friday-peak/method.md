# P0015　辅助客运行程的提前安排与后续路线调整

实例 `P0015-GoDurham-Friday-peak`　|　最优解

## 求解方法

将单独执行和合并执行的请求列为可选班次。第一阶段共同选班，第二阶段按情景选择保留、取消和替换操作。逐情景核对班次和订单覆盖，按概率合计成本，整数规划的可行值与全局界在数值容差内一致。

## 结果

目标值为 44.37918381551107。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0015 real "P0015-GoDurham-Friday-peak" --strict --solution "optimization_problem_sets/03a_public_transit_shared_mobility/Day-Ahead-Paratransit-Itinerary-Planning_IJOC(UTD-24)_2026/solutions/real/P0015-GoDurham-Friday-peak/optimal_solution.json"
```

输入文件 SHA-256 为 `3cb2753e412956b092248043f2b4f510b42671835ecf2bfdf07a41c77b5d75a1`。
