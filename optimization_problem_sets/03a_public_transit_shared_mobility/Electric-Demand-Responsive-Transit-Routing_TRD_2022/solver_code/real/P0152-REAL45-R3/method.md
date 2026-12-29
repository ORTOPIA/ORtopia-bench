# P0152　电动需求响应公交的多趟接送与机会充电

实例 `P0152-REAL45-R3`　|　上下界

## 求解方法

按车连接多趟接送任务。在每次接送和机会充电之后更新时刻、载客量和电量，逐段检查取送先后与续航。对照同一实例的两端界。

本条复用输入完全一致的存档求解证据。当前检查重算已给方案的可行性和可核验的目标部分。

## 结果

下界约为 2001.3819076023，上界约为 2001.3819076023，相对界宽为 4.9965476e-14%。端点以结果文件中的原始数值为准。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0152 real "P0152-REAL45-R3" --strict --solution "optimization_problem_sets/03a_public_transit_shared_mobility/Electric-Demand-Responsive-Transit-Routing_TRD_2022/solutions/real/P0152-REAL45-R3/bounds.json"
```

输入文件 SHA-256 为 `73dc5ada48914e927620f1ae60f43e4b265f26ec54d2a14669339624e6a4a4db`。
