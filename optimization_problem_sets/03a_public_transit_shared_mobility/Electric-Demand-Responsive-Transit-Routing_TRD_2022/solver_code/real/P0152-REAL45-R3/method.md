# P0152　电动需求响应公交的多趟接送与机会充电

实例 `P0152-REAL45-R3`　|　上下界

## 求解方法

按车连接多趟接送任务。在每次接送和机会充电之后更新时刻、载客量和电量，逐段检查取送先后与续航。对照同一实例的两端界。

## 结果

下界约为 10714.35341579，上界约为 10818.943638。相对界宽约为 0.966732%。完整精度见答案文件。

答案文件为 `bounds.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0152 real "P0152-REAL45-R3" --strict --solution "optimization_problem_sets/03a_public_transit_shared_mobility/Electric-Demand-Responsive-Transit-Routing_TRD_2022/solutions/real/P0152-REAL45-R3/bounds.json"
```

输入文件 SHA-256 为 `ccca505e4aaabcb8a6ca4530afd8d15c0017313b05ed3dd7bb2cf2eb8d711a28`。
