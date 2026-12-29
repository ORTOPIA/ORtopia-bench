# P0161　城市空中出行的合乘、起降点与充电安排

实例 `P0161-REAL45-R3`　|　参考解

## 求解方法

按飞行器构造有时间戳的起降序列。将可合乘的需求放入同一航段，沿航段更新充电与剩余电量，再合并各架次对起降点的占用。

## 结果

参考值为 -19744.649999999994。该结果未作全局最优性声明。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0161 real "P0161-REAL45-R3" --strict --solution "optimization_problem_sets/05_aviation_rail_maritime_ports/Shared-Urban-Air-Mobility-Scheduling_TRE_2026/solutions/real/P0161-REAL45-R3/reference_solution.json"
```

输入文件 SHA-256 为 `3eed971d8089b0eeb78d32b3d8836c8caf8ad1612462d4f24447f35c390cbc2d`。
