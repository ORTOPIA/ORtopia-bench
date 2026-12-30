# P0517　有限库存下的定价和跨销售季需求学习

实例 `empirical_01`　|　上下界

## 求解方法

跨季保存定价与库存历史。以季首累计销量反馈策略给出收益下界，用允许预见未来需求的连续决策松弛给出上界。

## 结果

下界约为 1171.391505132，上界约为 1174.378355439。相对界宽约为 0.254983%。完整精度见答案文件。

答案文件为 `bounds.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0517 real "empirical_01" --strict --solution "optimization_problem_sets/08_finance_business/Price-Learning-Under-Finite-Inventories_OR(UTD-24)_2015/solutions/real/empirical_01/bounds.json"
```

输入文件 SHA-256 为 `49aa091a967b9c853967739960b835fa2eaa7e79e027ae83962fe5d32c44067c`。
