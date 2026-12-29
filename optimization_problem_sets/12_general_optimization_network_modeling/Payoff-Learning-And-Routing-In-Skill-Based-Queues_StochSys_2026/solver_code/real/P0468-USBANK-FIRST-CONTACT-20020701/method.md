# P0468　顾客路由、服务器分配与收益学习决策问题

实例 `P0468-USBANK-FIRST-CONTACT-20020701`　|　最优解

## 求解方法

以长期平均奖励率线性规划给出收益上限。按可达策略恢复路由与服务分配，核查稳定流量和对应收益。

本条复用输入完全一致的存档求解证据。当前检查重算已给方案的可行性和可核验的目标部分。

## 结果

目标值为 2184.9781420765025。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0468 real "P0468-USBANK-FIRST-CONTACT-20020701" --strict --solution "optimization_problem_sets/12_general_optimization_network_modeling/Payoff-Learning-And-Routing-In-Skill-Based-Queues_StochSys_2026/solutions/real/P0468-USBANK-FIRST-CONTACT-20020701/optimal_solution.json"
```

输入文件 SHA-256 为 `ec3c58b6f93921868edfa5c96e0b32c9246c8e1536130a58fddbddd8a41b866a`。
