# P0503　按到车信息选择候车或乘车以提高准点到达概率

实例 `empirical_01`　|　最优解

## 求解方法

按到站信息比较搭乘后按时到达的概率与继续等候的条件成功概率，从截止时刻向前递推。以有理数计算行动价值并保留对应规则。

## 结果

目标值为 0.8130635586479543。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0503 real "empirical_01" --strict --solution "optimization_problem_sets/03a_public_transit_shared_mobility/Stochastic-On-Time-Transit-Arrival_TRB_2019/solutions/real/empirical_01/optimal_solution.json"
```

输入文件 SHA-256 为 `e08ea18ae206e94109757ef8798cb700fdf1fa181be211eff64987083cd53617`。
