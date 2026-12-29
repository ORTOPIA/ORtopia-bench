# P0465　零售商每期应定什么价、把库存补到多少？

实例 `P0465-MarkVend-Analytic-Feedback`　|　参考解

## 求解方法

按首轮、中间轮和末轮分别拟合两期报价与订货目标。用有理数覆盖全部连续状态及所有历史可测策略求收益上界。

1. 在已知样本上的离线比较中，各轮先根据目标库存接货，次期按上期需求和阈值决定是否补充，报价固定。将中间轮和首末轮的联合报价分别取到 0.01 美分，再完整复算。
2. 连续上界使用 W_n=V_n−44x。每格对价格对应均值的凹二次阶段贡献取极大值，转移后取两格中较高的 W−h 再按原均匀混合分布积分。价格、库存和转移都在外覆盖中，未取离散策略极值冒充原上界。
3. 正尾部所有库存超过 40 的状态，转移后一定为正，持有成本至少 9(40−需求上限)。负库存末期 W1=max((85p−31)d)−13x，倒数第二期及更早分别以负状态上界和订货价值作递推。每步向上取整为 1/4096 美分。

## 结果

参考值为 107.36832095500979。该结果未作全局最优性声明。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0465 real "P0465-MarkVend-Analytic-Feedback" --strict --solution "optimization_problem_sets/08_finance_business/Dynamic-Retail-Pricing-And-Replenishment-With-Unknown-Demand_MS(UTD-24)_2022/solutions/real/P0465-MarkVend-Analytic-Feedback/reference_solution.json"
```

输入文件 SHA-256 为 `420e2f9b7cab4342987287d94f09cd72910befe6a0d788a85405490bfb0530af`。
