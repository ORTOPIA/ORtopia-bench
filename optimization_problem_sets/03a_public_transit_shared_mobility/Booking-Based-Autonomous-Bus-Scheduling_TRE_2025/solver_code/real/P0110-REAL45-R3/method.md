# P0110　预约公交的乘客排队与车辆接续时刻

实例 `P0110-REAL45-R3`　|　最优解

## 求解方法

按班次执行候车、登车和剩余队列的递推。同步检查车辆到达后能否接续下一班，汇总乘客等待和模型规定的运营代价。

本条复用输入完全一致的存档求解证据。当前检查重算已给方案的可行性和可核验的目标部分。

## 结果

目标值为 0.43380545380545377。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0110 real "P0110-REAL45-R3" --strict --solution "optimization_problem_sets/03a_public_transit_shared_mobility/Booking-Based-Autonomous-Bus-Scheduling_TRE_2025/solutions/real/P0110-REAL45-R3/optimal_solution.json"
```

输入文件 SHA-256 为 `0fa9c4613f6da42ef0e4a298ff27d9331b974fea50abc8173436c26492e74631`。
