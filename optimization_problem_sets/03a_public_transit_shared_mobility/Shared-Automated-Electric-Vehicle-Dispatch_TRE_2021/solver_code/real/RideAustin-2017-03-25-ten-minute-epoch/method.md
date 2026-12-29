# P0451　共享自动驾驶电动汽车派车与顾客指派问题

实例 `RideAustin-2017-03-25-ten-minute-epoch`　|　最优解

## 求解方法

建立车辆与请求之间的可行指派边，允许车辆闲置。核对每台车和请求至多配对一次，求解完整指派问题并恢复派车决策。

## 结果

目标值为 -37242.20216606497。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0451 real "RideAustin-2017-03-25-ten-minute-epoch" --strict --solution "optimization_problem_sets/03a_public_transit_shared_mobility/Shared-Automated-Electric-Vehicle-Dispatch_TRE_2021/solutions/real/RideAustin-2017-03-25-ten-minute-epoch/optimal_solution.json"
```

输入文件 SHA-256 为 `f115b7f3f25bb16950a55f41898287da9742d4f5a8536c7321b9ef4edbc2ccb2`。
