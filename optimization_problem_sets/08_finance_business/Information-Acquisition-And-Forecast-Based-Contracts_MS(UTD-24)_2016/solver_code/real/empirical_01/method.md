# P0472　生产商合同菜单设计与销售商信息获取决策问题

实例 `empirical_01`　|　上下界

## 求解方法

全局激励约束给出的佣金二阶矩下界及信息精度的一元严格凹优化。

## 结果

下界约为 25.88952284077，上界约为 25.88952294075。相对界宽约为 3.86209e-07%。完整精度见答案文件。

答案文件为 `bounds.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0472 real "empirical_01" --strict --solution "optimization_problem_sets/08_finance_business/Information-Acquisition-And-Forecast-Based-Contracts_MS(UTD-24)_2016/solutions/real/empirical_01/bounds.json"
```

输入文件 SHA-256 为 `68680c49650fb46daeb78030848c8c3ac3718f1c2fa361d018e0ec4b615d95b1`。
