# P0202　双层集装箱港的泊位岸桥与堆场安排

实例 `P0202-REAL45-R3`　|　最优解

## 求解方法

对每船每景，基础延迟 χ 与恢复延迟 ρ 之和至少是最早可开工期加最短型谱时长减 1 再减 be 的正部。按概率加权为所有时刻方案的下界。逐船枚举从最小专用块到 S 的所有整数，排除 L−zσ<−z 的不可行值，按每景连续共享量 max(0,L/z−σ) 和符号决定 π、τ，放松船间容量求独立下界。两部分均由同一经过完整泊位、双层容量及堆场复核的方案达到。

## 结果

目标值为 776.8964424386528。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0202 real "P0202-REAL45-R3" --strict --solution "optimization_problem_sets/05_aviation_rail_maritime_ports/Two-Story-Container-Port-Planning_TRC_2024/solutions/real/P0202-REAL45-R3/optimal_solution.json"
```

输入文件 SHA-256 为 `3800191fcd3514c111656983e1e20d6fb759feaff9ddf271b414ed262a44f685`。
