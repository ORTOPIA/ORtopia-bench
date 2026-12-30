# P0505　重负荷下的两类客户与两台服务器调度

实例 `empirical_01`　|　参考解

## 求解方法

将共享期搜索扩大至 24 分钟，随后固定分流。按冻结递推复核，另对所有策略证明服务能力下界。

## 结果

目标值为 16.414032900842507。

答案文件为 `reference_solution.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0505 real "empirical_01" --strict --solution "optimization_problem_sets/12_general_optimization_network_modeling/Heavy-Traffic-Switched-Parallel-Server-Control_StochSys_2024/solutions/real/empirical_01/reference_solution.json"
```

输入文件 SHA-256 为 `07753ac66b87f59be1ca2f583b6a825dffc1ad46ce729acd83d7cc3d839f4337`。
