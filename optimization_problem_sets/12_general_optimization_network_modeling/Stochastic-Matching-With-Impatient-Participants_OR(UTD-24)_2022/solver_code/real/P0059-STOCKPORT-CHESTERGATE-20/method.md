# P0059　持续到达与耐心流失下的长期配对

实例 `P0059-STOCKPORT-CHESTERGATE-20`　|　最优解

## 求解方法

写出各类型的平稳流量平衡，将到达、匹配和耐心耗尽三种流量分开。以流量上界限制长期收益，核对给定策略的匹配率达到该界。

本条复用输入完全一致的存档求解证据。当前检查重算已给方案的可行性和可核验的目标部分。

## 结果

目标值为 6.613136498001107。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0059 real "P0059-STOCKPORT-CHESTERGATE-20" --strict --solution "optimization_problem_sets/12_general_optimization_network_modeling/Stochastic-Matching-With-Impatient-Participants_OR(UTD-24)_2022/solutions/real/P0059-STOCKPORT-CHESTERGATE-20/optimal_solution.json"
```

输入文件 SHA-256 为 `ffc78787d1891ab2eaf8af601579e1395f09c1bd8b679964f5f66fa3776657ff`。
