# P0048　按客户簇连续服务的车辆配送

实例 `I011`　|　最优解

## 求解方法

将同一客户簇的访问保持为连续区段，逐车还原区段间与区段内的行驶弧。检查车辆容量、连续性和每位客户的唯一覆盖，按路线累计费用。

本条复用输入完全一致的存档求解证据。当前检查重算已给方案的可行性和可核验的目标部分。

## 结果

目标值为 13015.95。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0048 real "I011" --strict --solution "optimization_problem_sets/01a_freight_delivery/Clustered-Customer-Vehicle-Routing_OR(UTD-24)_2014/solutions/real/I011/optimal_solution.json"
```

输入文件 SHA-256 为 `af319951bfff8b3aed88e3c6aae3889221109c5172bd631d48aeab81a12155fb`。
