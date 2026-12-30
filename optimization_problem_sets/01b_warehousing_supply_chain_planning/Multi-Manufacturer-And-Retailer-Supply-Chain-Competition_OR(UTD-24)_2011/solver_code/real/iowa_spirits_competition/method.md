# P0475　制造商生产、零售商订货与批发定价问题

实例 `iowa_spirits_competition`　|　参考解

## 求解方法

逐种产品解析销售门槛，枚举所有可能活跃厂商集合和均衡价，再做每家厂商全连续域的单边偏离检验。

## 结果

各项结果保存在答案文件的 benchmark.value 字段。

答案文件为 `reference_solution.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0475 real "iowa_spirits_competition" --strict --solution "optimization_problem_sets/01b_warehousing_supply_chain_planning/Multi-Manufacturer-And-Retailer-Supply-Chain-Competition_OR(UTD-24)_2011/solutions/real/iowa_spirits_competition/reference_solution.json"
```

输入文件 SHA-256 为 `087719432c17295216a47933c755c62f742f3fa81e8ec478fa561e745589df51`。
