# P0446　航空公司旅程预订接受决策问题

实例 `bts_bet_anc_sea_20261208`　|　上下界

## 求解方法

按到达的旅程请求和剩余航段座位查策略表，接受后一次扣减全部相关航段的座位。按票价表核对策略收益保证，与同一网络的全局上界配对。

本条复用输入完全一致的存档求解证据。当前检查重算已给方案的可行性和可核验的目标部分。

## 结果

下界约为 54008.57922278，上界约为 54008.57922596，相对界宽为 5.8879534e-09%。端点以结果文件中的原始数值为准。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0446 real "bts_bet_anc_sea_20261208" --strict --solution "optimization_problem_sets/05_aviation_rail_maritime_ports/Airline-Network-Booking-Acceptance_MS(UTD-24)_1998/solutions/real/bts_bet_anc_sea_20261208/bounds.json"
```

输入文件 SHA-256 为 `1edd143f4703fcc323f4e39b965a3ed867c39711c8dce8ccedba2e64ce523bb6`。
