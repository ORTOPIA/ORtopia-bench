# P0124　电动公交接续与充电配置

实例 `P0124-REAL45-R3`　|　参考解

## 求解方法

四个并行邻域交换整车班次链，每次全表重排充电时段与跨时占用。候选均经原程序重放，下界只使用完整分支定价证据。

保留原登记 148 班与所有充电占用，四路班次交换构造上界。下界对车种与站点数分支，并将末班返库补电也按六段定价。各段只在可达性中使用段上端，定价在允许区间取端点。按至多 13 辆车修正负约化成本，未封闭分支保留继承界。

## 结果

参考值为 3348.448988521637。该结果未作全局最优性声明。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0124 real "P0124-REAL45-R3" --strict --solution "optimization_problem_sets/03a_public_transit_shared_mobility/Electric-Bus-Scheduling-And-Charger-Planning_TRC_2023/solutions/real/P0124-REAL45-R3/reference_solution.json"
```

输入文件 SHA-256 为 `4c3851530d7f5eb5e703a91e12cee451dc572e168bff2fb0c424f86e475f455f`。
