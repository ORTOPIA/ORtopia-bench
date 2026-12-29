# P0347　将包裹配送分给卡车与区域机器人

实例 `I011`　|　最优解

## 求解方法

按区域将分配给机器人的包裹表示为子集，余下包裹由卡车承担。对各分区的可行组合计算费用，并以分区子集证书核对全局界。

本条复用输入完全一致的存档求解证据。当前检查重算已给方案的可行性和可核验的目标部分。

## 结果

目标值为 7216.0。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0347 real "I011" --strict --solution "optimization_problem_sets/01a_freight_delivery/Robot-Van-Parcel-Allocation_TRE_2025/solutions/real/I011/optimal_solution.json"
```

输入文件 SHA-256 为 `c8dee1cd9b5f165aac23499d94b89325730fca8d84f2e40fa5607372eb5df3a5`。
