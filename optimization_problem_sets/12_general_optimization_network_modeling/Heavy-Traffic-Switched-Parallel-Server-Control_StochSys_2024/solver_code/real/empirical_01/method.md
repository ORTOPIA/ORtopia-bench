# P0505　重负荷下的两类客户与两台服务器调度

实例 `empirical_01`　|　参考解

## 求解方法

将共享期搜索扩大至 24 分钟，随后固定分流。按冻结递推复核，另对所有策略证明服务能力下界。

1. 沿用完整 6 个独立更新过程及顾客等待、在服成本。共享期优先派第 0 类，优先启用第 0 台，不检查未揭示的服务时长。共享结束时已在服工作完成，其后分流。核验器计算到无限期的折现成本。
2. 原式任一可行策略满足 T_ik(t)≤t。故 X_i(t) 至少为 A_i(t)−S_i0(t)−S_i1(t) 的正部。此下界不要求队列政策具有固定策略结构。
3. 全部有效间隔为正整数。在各整数分钟 n，对每个过程按首间隔递推更新计数分布。每项质量向下取至 10⁻¹⁴，按独立性相乘。每类前 80 个区间的非负短缺用五阶泰勒下界折现，其余非负项忽略。

## 结果

参考值为 16.414032900842507。该结果未作全局最优性声明。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0505 real "empirical_01" --strict --solution "optimization_problem_sets/12_general_optimization_network_modeling/Heavy-Traffic-Switched-Parallel-Server-Control_StochSys_2024/solutions/real/empirical_01/reference_solution.json"
```

输入文件 SHA-256 为 `07753ac66b87f59be1ca2f583b6a825dffc1ad46ce729acd83d7cc3d839f4337`。
