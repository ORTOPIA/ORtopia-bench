# P0004　众包末端配送的订单分配与忙时工资安排

实例 `P0004-LaDe-Shanghai-peak-robust`　|　最优解

## 求解方法

全部时限形如 A/P+B≤α，逐条求交并加负荷上界。最小工资使 P×工资×R=3600K，代入后第三方成本随 P 递减，取可行右端点。

## 结果

目标值为 666.0339468686241。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0004 real "P0004-LaDe-Shanghai-peak-robust" --strict --solution "optimization_problem_sets/01a_freight_delivery/Crowdsourced-Last-Mile-Delivery_MSOM(UTD-24)_2022/solutions/real/P0004-LaDe-Shanghai-peak-robust/optimal_solution.json"
```

输入文件 SHA-256 为 `85f76ea2f67bcfa9c43cc232b7f3aa764f7f718d18b0a88bb75535541c3a7c95`。
