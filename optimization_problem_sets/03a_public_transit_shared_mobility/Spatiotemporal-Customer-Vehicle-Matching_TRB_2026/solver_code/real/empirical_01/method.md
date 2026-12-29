# P0500　客户与车辆的集单间隔和分区匹配半径

实例 `empirical_01`　|　参考解

## 求解方法

在各集单区间选取批次间隔与各区域匹配半径。按半径计算可匹配概率并核对客户及车辆两侧的流量，再累计等待与接载成本。

## 结果

参考值为 594.37215517905。该结果未作全局最优性声明。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0500 real "empirical_01" --strict --solution "optimization_problem_sets/03a_public_transit_shared_mobility/Spatiotemporal-Customer-Vehicle-Matching_TRB_2026/solutions/real/empirical_01/reference_solution.json"
```

输入文件 SHA-256 为 `e7136a7d8bbd9e977e7c5127602add48801830dac8503ab39793966e1b2bb5e7`。
