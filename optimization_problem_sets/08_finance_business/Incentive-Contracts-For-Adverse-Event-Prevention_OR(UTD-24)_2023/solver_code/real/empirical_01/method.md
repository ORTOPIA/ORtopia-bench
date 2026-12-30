# P0508　按不良事件调整流量分配与激励支付

实例 `empirical_01`　|　最优解

## 求解方法

非负支付给出全合同上界，零支付可预测合同精确达到。

## 结果

目标值为 354935120/19721。

答案文件为 `optimal_solution.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0508 real "empirical_01" --strict --solution "optimization_problem_sets/08_finance_business/Incentive-Contracts-For-Adverse-Event-Prevention_OR(UTD-24)_2023/solutions/real/empirical_01/optimal_solution.json"
```

输入文件 SHA-256 为 `38c6f62dc6c3ab3f1597acabd8ed1061b63d8df5bf7aa2a48f7a7f3efe519a53`。
