# P0483　动态接送任务的两步预测分派

实例 `nyc_queens_brooklyn_202002`　|　最优解

## 求解方法

两阶段整数精确枚举与需求条件分解

1. 从核验器读取路段、在途车辆和订单频数三张原始表，独立用 Floyd–Warshall 算最短路。对每辆车全部三种根插入，核对载客量、先上后下以及固定路线顺序。每辆车的首站均晚于下一次来电，按输入给定的路段与并列规则推进。
2. 条件于固定首步和下一笔订单，逐段按式 (8)、(9)、(16) 计算驾驶与在车乘客的时间成本以及上车等待成本。未接首单的 87 辆车每车 3 种插入，接首单车 10 种。缓存不变车辆的全量成本，不删除可行动作。
3. 第二阶段各需求分支无跨分支决策耦合，所以各自的最小增量之频数加权和就是该根动作可达下界。对全部根动作取小得到全局下界。附表逐一列出根动作的加权分子。见证给出共同首步和所有条件动作，达到下界。

## 结果

目标值为 7255.354047821337。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0483 real "nyc_queens_brooklyn_202002" --strict --solution "optimization_problem_sets/03a_public_transit_shared_mobility/Hybrid-Adaptive-Pickup-And-Delivery-Control_TS_2009/solutions/real/nyc_queens_brooklyn_202002/optimal_solution.json"
```

输入文件 SHA-256 为 `bc42f625713c2f7a9f70aba47096c5cac3a08183de561a2b2747752695dc859d`。
