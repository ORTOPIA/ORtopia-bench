# P0115　十二小时区域网约车定价与司机报酬

实例 `P0115-REAL45-R3`　|　最优解

## 求解方法

将每小时的可选定价作为动作，在给定收入表与转移表上从第十二小时向前递推。逐个状态对即时收入加条件延续价值取最大，保存对应动作。

## 结果

目标值为 3208.590933127437。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0115 real "P0115-REAL45-R3" --strict --solution "optimization_problem_sets/08_finance_business/Ridesharing-Pricing-And-Driver-Compensation_TRC_2022/solutions/real/P0115-REAL45-R3/optimal_solution.json"
```

输入文件 SHA-256 为 `fead453ab796c0d02872d2999de41850e1871f0d5d8f74df11a5201e1d2965ad`。
