# P0532　风险加权下的最优匹配

实例 `P0532-REAL45-R3`　|　参考解

## 求解方法

以同一均匀分位数生成两个边缘变量。低于切点时同向匹配，高于切点时反向匹配。按分位区间累计风险加权费用并核对边缘分布。

## 结果

参考值为 2.0893582050067656。该结果未作全局最优性声明。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0532 real "P0532-REAL45-R3" --strict --solution "optimization_problem_sets/12_general_optimization_network_modeling/Distorted-Optimal-Transport_MOR_2026/solutions/real/P0532-REAL45-R3/reference_solution.json"
```

输入文件 SHA-256 为 `5be91957f60daedfa90b46a6575cfeeb3f6a980a88ea679b9cb7cf5e3b984454`。
