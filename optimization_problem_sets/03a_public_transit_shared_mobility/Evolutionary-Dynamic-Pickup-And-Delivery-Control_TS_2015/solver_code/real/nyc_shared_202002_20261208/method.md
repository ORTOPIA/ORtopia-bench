# P0484　不确定订单下的预测接送路径规划

实例 `nyc_shared_202002_20261208`　|　最优解

## 求解方法

对各个可行首步分别按订单揭示顺序计算后续接送成本。在根节点逐项比较首步候选及延续值，用相等的两侧界确定选择。

本条复用输入完全一致的存档求解证据。当前检查重算已给方案的可行性和可核验的目标部分。

## 结果

目标值为 1908.6268129079042。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0484 real "nyc_shared_202002_20261208" --strict --solution "optimization_problem_sets/03a_public_transit_shared_mobility/Evolutionary-Dynamic-Pickup-And-Delivery-Control_TS_2015/solutions/real/nyc_shared_202002_20261208/optimal_solution.json"
```

输入文件 SHA-256 为 `2529c44d6d09009c19ad6f95dac041fa8caa1d5cca6d63814ee3270bb7bbb44d`。
