# P0491　泊松到达率未知时有限库存的贝叶斯动态定价

实例 `empirical_01`　|　上下界

## 求解方法

贝叶斯后验库存控制的分段线性上下解。

## 结果

下界约为 131.7933276935，上界约为 131.9592055854。相对界宽约为 0.125862%。完整精度见答案文件。

答案文件为 `bounds.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0491 real "empirical_01" --strict --solution "optimization_problem_sets/08_finance_business/Bayesian-Dynamic-Pricing-With-Unknown-Market-Response_OR(UTD-24)_2010/solutions/real/empirical_01/bounds.json"
```

输入文件 SHA-256 为 `b0284c0732b66c0ed47c22e9a775aaa35860c3aa635ed8f739e31d62b28b73c6`。
