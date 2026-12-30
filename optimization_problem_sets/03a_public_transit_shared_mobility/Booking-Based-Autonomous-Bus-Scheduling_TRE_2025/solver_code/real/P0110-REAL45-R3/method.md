# P0110　预约公交的乘客排队与车辆接续时刻

实例 `P0110-REAL45-R3`　|　上下界

## 求解方法

按班次执行候车、登车和剩余队列的递推。同步检查车辆到达后能否接续下一班，汇总乘客等待和模型规定的运营代价。

## 结果

下界约为 0.4338054438055，上界约为 0.4338054638055。相对界宽约为 4.61036e-06%。完整精度见答案文件。

答案文件为 `bounds.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0110 real "P0110-REAL45-R3" --strict --solution "optimization_problem_sets/03a_public_transit_shared_mobility/Booking-Based-Autonomous-Bus-Scheduling_TRE_2025/solutions/real/P0110-REAL45-R3/bounds.json"
```

输入文件 SHA-256 为 `050b175279f4f5aa77f20ca294b2a587d57e64c7aef17bb31f187ae47eafe932`。
