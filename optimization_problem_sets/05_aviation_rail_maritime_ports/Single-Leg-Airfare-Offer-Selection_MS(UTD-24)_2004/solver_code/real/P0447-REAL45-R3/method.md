# P0447　单一航段机票产品开放决策问题

实例 `P0447-REAL45-R3`　|　最优解

## 求解方法

对每个剩余期数和座位状态枚举全部可开放的票价菜单。按首选及替代顺序计算销售概率，向前一期回代即期票款和后续座位价值。

## 结果

目标值为 4577202.223376897。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0447 real "P0447-REAL45-R3" --strict --solution "optimization_problem_sets/05_aviation_rail_maritime_ports/Single-Leg-Airfare-Offer-Selection_MS(UTD-24)_2004/solutions/real/P0447-REAL45-R3/optimal_solution.json"
```

输入文件 SHA-256 为 `dc27c51bbd75ff647c00c22d0b048171dc5158f802474fd5d60feddb007681ec`。
