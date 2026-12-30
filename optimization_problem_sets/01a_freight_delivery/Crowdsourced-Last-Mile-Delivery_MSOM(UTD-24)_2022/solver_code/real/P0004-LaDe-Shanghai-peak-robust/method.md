# P0004　众包末端配送的订单分配与忙时工资安排

实例 `P0004-LaDe-Shanghai-peak-robust`　|　上下界

## 求解方法

逐批将时限写成 A/P+B≤α，与负荷上限求交。用最低收益约束确定忙时工资，分别用必要条件和可行的接单率、工资组合给出下界及上界。

## 结果

下界约为 666.0302729611，上界约为 666.0302729611。相对界宽约为 3.04797e-19%。完整精度见答案文件。

答案文件为 `bounds.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0004 real "P0004-LaDe-Shanghai-peak-robust" --strict --solution "optimization_problem_sets/01a_freight_delivery/Crowdsourced-Last-Mile-Delivery_MSOM(UTD-24)_2022/solutions/real/P0004-LaDe-Shanghai-peak-robust/bounds.json"
```

输入文件 SHA-256 为 `a3327739ebdbe47eaf733d1bab9d36efae132e7e81244cba0fffc60299d7e67b`。
