# P0408　安排包裹柜配送与无人机空载调位

实例 `P0408-SP-annual-single-pad`　|　最优解

## 求解方法

由连通割对偶下界和同值可行调度证得空飞总里程最优。

## 结果

目标值为 1053233.0。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0408 real "P0408-SP-annual-single-pad" --strict --solution "optimization_problem_sets/06_unmanned_aerial_vehicles/Locker-Drone-Delivery-Repositioning_TRB_2024/solutions/real/P0408-SP-annual-single-pad/optimal_solution.json"
```

输入文件 SHA-256 为 `645ebc7ebfd666c3cc7011cddfb91029f330153d77adfd0e23d6a162d3c0073a`。
