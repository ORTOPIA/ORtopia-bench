# P0124　电动公交接续与充电配置

实例 `P0124-REAL45-R3`　|　参考解

## 求解方法

四个并行邻域交换整车班次链，每次全表重排充电时段与跨时占用。候选均经原程序重放，下界只使用完整分支定价证据。

## 结果

目标值为 13305.063552355065。

答案文件为 `reference_solution.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0124 real "P0124-REAL45-R3" --strict --solution "optimization_problem_sets/03a_public_transit_shared_mobility/Electric-Bus-Scheduling-And-Charger-Planning_TRC_2023/solutions/real/P0124-REAL45-R3/reference_solution.json"
```

输入文件 SHA-256 为 `3e46446a0395fff9c392d1e09d58c8102094e63a41397b4a4235314e39c7125a`。
