# P0160　异质电动车队的节能路径及充电安排

实例 `P0160-Rio-cargo-bike-full-shift`　|　最优解

## 求解方法

对早时段前缀枚举所有客户和绕行站。用能补满的最早各站的最大累计补电量和准备时长给时段切换的乐观条件。满足切换条件或已行驶五段后，放松为低耗时段并省略充电绕行，因三角不等式给下界。按子集与终点动态规划剩余距离，枚举全部容量可行的三车任务划分。

## 结果

目标值为 8668102.0。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0160 real "P0160-Rio-cargo-bike-full-shift" --strict --solution "optimization_problem_sets/01a_freight_delivery/Energy-Efficient-Electric-Fleet-Routing_TRE_2024/solutions/real/P0160-Rio-cargo-bike-full-shift/optimal_solution.json"
```

输入文件 SHA-256 为 `923d14ab4500db96dcc9fb3ece51e112040eed654544c6ce242c70ed9946ec9b`。
