# P0161　城市空中出行的合乘、起降点与充电安排

实例 `P0161-REAL45-R3`　|　参考解

## 求解方法

固定其余飞机的时空占用，对单架飞机按机场、时刻与电量做动态规划。交替更新各架次，按实际拼乘组核算收益与成本。 在独立的输出目录运行 refine_real.py，以已发布的方案为起点继续搜索。可用 SEARCH_SEED 指定随机种子。

## 结果

目标值为 -18016.869999999984。

答案文件为 `reference_solution.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0161 real "P0161-REAL45-R3" --strict --solution "optimization_problem_sets/05_aviation_rail_maritime_ports/Shared-Urban-Air-Mobility-Scheduling_TRE_2026/solutions/real/P0161-REAL45-R3/reference_solution.json"
```

输入文件 SHA-256 为 `3eed971d8089b0eeb78d32b3d8836c8caf8ad1612462d4f24447f35c390cbc2d`。
