# P0435　选择颜色不重复的连通群组及其边界

实例 `I011`　|　参考解

## 求解方法

从稀疏图中重建选定的顶点和连接关系。在各连通分量中检验颜色唯一性与连通性，按选定顶点及原题权重计算目标。仅报告该可行构造。

## 结果

参考值为 1.0。该结果未作全局最优性声明。

## 核验

核验器逐段恢复森林和成员关系数组，校验原始系数的 SHA-256。

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0435 real "I011" --strict --solution "optimization_problem_sets/12_general_optimization_network_modeling/Color-Constrained-Network-Grouping_IJOC(UTD-24)_2026/solutions/real/I011/reference_solution.json"
```

输入文件 SHA-256 为 `efa06b8b809e746fb25b4f0a275c6b43deb93d97d5940d6b1558a7ff91e3dc22`。
