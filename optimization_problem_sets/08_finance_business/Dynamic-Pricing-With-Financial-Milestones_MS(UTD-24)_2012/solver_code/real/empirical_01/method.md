# P0486　商品定价与销量及收入里程碑罚金问题

实例 `empirical_01`　|　上下界

## 求解方法

按库存和剩余时间反馈的价格表，双里程碑连续时间生成元上下界。

## 结果

下界约为 267.1791089357，上界约为 267.3789863636。相对界宽约为 0.0748103%。完整精度见答案文件。

答案文件为 `bounds.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0486 real "empirical_01" --strict --solution "optimization_problem_sets/08_finance_business/Dynamic-Pricing-With-Financial-Milestones_MS(UTD-24)_2012/solutions/real/empirical_01/bounds.json"
```

输入文件 SHA-256 为 `64b80672a1d886a8b5a05b166e8856893323486f3c151b111a49a23001e9e70e`。
