# P0498　动态定价

实例 `P0498-FOOD23-PRIVATE-MLE-PRICING-v2`　|　上下界

## 求解方法

将报价策略代入需求响应，递推剩余销售机会并累加净收入。将该策略的可行收益与同一输入的全局上界配对。

## 结果

下界约为 288275.1971412，上界约为 288822.6244583。相对界宽约为 0.189897%。完整精度见答案文件。

答案文件为 `bounds.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0498 real "P0498-FOOD23-PRIVATE-MLE-PRICING-v2" --strict --solution "optimization_problem_sets/08_finance_business/Privacy-Preserving-Dynamic-Personalized-Pricing_MS(UTD-24)_2021/solutions/real/P0498-FOOD23-PRIVATE-MLE-PRICING-v2/bounds.json"
```

输入文件 SHA-256 为 `0e05391badf8239578141995469e8fee1b6c36feb29e4a15114f0ceb2ba484cc`。
