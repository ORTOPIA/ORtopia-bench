# P0215　多期矿山计划选择与港口矿石配送

实例 `P0215-REAL45-R3`　|　上下界

## 求解方法

枚举矿山计划组合，在各组合内求解生产、库存、质量偏差和到港运输的线性规划。用对偶价格构造下界，按已核定的运输量计算上界。

## 结果

下界约为 -599786847.3528，上界约为 -599786847.3328。相对界宽约为 3.34917e-09%。完整精度见答案文件。

答案文件为 `bounds.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0215 real "P0215-REAL45-R3" --strict --solution "optimization_problem_sets/02_industrial_production_scheduling/Multi-Period-Mine-Port-Planning_MS(UTD-24)_2016/solutions/real/P0215-REAL45-R3/bounds.json"
```

输入文件 SHA-256 为 `a9109215a37d790b16a22f613c057806522ee3468a0cd1fdf19407b322ccbfdd`。
