# P0027　考虑潜在乘客采用意愿的多方式公交网络设计

实例 `P0027-Manhattan-five-hub-peak`　|　最优解

## 求解方法

按节点净度数穷举所有平衡线路。对固定线路计算核心乘客最短路和潜在乘客的原始时间上限，逐个穷举在费用限制内的简单路径。任何附加循环至少多付两条弧的最低费用，无法排除时只取零下界。所有不能改进的设计均用非负剩余成本排除。

## 结果

目标值为 13893.32007018。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0027 real "P0027-Manhattan-five-hub-peak" --strict --solution "optimization_problem_sets/03a_public_transit_shared_mobility/Adoption-Aware-Multimodal-Transit-Design_IJOC(UTD-24)_2024/solutions/real/P0027-Manhattan-five-hub-peak/optimal_solution.json"
```

输入文件 SHA-256 为 `5155f07ca0ff23e0f96afd7295fb180fc8ed3cebeb0f1e26abb988b4c029f2bb`。
