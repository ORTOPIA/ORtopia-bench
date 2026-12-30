# P0465　零售商每期应定什么价、把库存补到多少？

实例 `P0465-MarkVend-Analytic-Feedback`　|　参考解

## 求解方法

按首轮、中间轮和末轮分别拟合两期报价与订货目标。用有理数覆盖全部连续状态及所有历史可测策略求收益上界。

## 结果

目标值为 122764222091198537983084089663791/1143393330539648030273437500000。

答案文件为 `reference_solution.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0465 real "P0465-MarkVend-Analytic-Feedback" --strict --solution "optimization_problem_sets/08_finance_business/Dynamic-Retail-Pricing-And-Replenishment-With-Unknown-Demand_MS(UTD-24)_2022/solutions/real/P0465-MarkVend-Analytic-Feedback/reference_solution.json"
```

输入文件 SHA-256 为 `420e2f9b7cab4342987287d94f09cd72910befe6a0d788a85405490bfb0530af`。
