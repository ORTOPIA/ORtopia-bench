# P0497　随机废物产生量下的清运库存路径问题

实例 `portugal_sensor_waste`　|　上下界

## 求解方法

有理路线定价、载重约束下的完整路径排除与整数覆盖分支。

## 结果

下界约为 29.250059536，上界约为 29.52780234596。相对界宽约为 0.940615%。完整精度见答案文件。

答案文件为 `bounds.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0497 real "portugal_sensor_waste" --strict --solution "optimization_problem_sets/01b_warehousing_supply_chain_planning/Rich-Vehicle-Routing-With-Stochastic-Demands_TRB_2018/solutions/real/portugal_sensor_waste/bounds.json"
```

输入文件 SHA-256 为 `77aaf709b8d16689a91d74b7a9fe8a2387f3d41602d628c995342680147c2e86`。
