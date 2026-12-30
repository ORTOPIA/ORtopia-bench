# P0495　考虑公交换乘和空车调位的合乘派单

实例 `rideaustin_capmetro_20160813_evening_dispatch`　|　参考解

## 求解方法

从带日期的路网重建时变行程。逐次核对乘客先取后送、车辆容量、转乘及移库费用，计算方案的总成本。

## 结果

各项结果保存在答案文件的 benchmark.value 字段。

答案文件为 `reference_solution.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0495 real "rideaustin_capmetro_20160813_evening_dispatch" --strict --solution "optimization_problem_sets/03a_public_transit_shared_mobility/Ridesharing-Dispatch-Repositioning-And-Transit-Transfers_TRE_2019/solutions/real/rideaustin_capmetro_20160813_evening_dispatch/reference_solution.json"
```

输入文件 SHA-256 为 `7b392ef0d5a7b11d089d37bb9160b33969eedbcaf6cbac3362f941e05875e4d5`。
