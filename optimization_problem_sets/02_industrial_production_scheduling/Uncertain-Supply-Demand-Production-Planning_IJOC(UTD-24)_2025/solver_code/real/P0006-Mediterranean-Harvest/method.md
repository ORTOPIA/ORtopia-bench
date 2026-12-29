# P0006　产量选择影响供需分布的多工厂生产与销售安排

实例 `P0006-Mediterranean-Harvest`　|　最优解

## 求解方法

按每种作物、每个面积档位组合构造二维矩形，使用所有年份的产量等于需求的直线分割。每块区域上收益为仿射函数，扣除两地土地影子价格后，最大值必在角点达到。逐叶以非负土地价格乘容量加各作物最大净值为上界，按档位互斥且穷尽分支。全部比较和原始方案用有理数复核。

## 结果

目标值为 7571393425384.5。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0006 real "P0006-Mediterranean-Harvest" --strict --solution "optimization_problem_sets/02_industrial_production_scheduling/Uncertain-Supply-Demand-Production-Planning_IJOC(UTD-24)_2025/solutions/real/P0006-Mediterranean-Harvest/optimal_solution.json"
```

输入文件 SHA-256 为 `6ffc211c1cdca1d1dad175375d3cbc9d0e22e25aab46c944fc7a7534c097f22c`。
