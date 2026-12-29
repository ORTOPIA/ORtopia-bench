# P0450　航空公司座位估值与订票收益估计问题

实例 `bts_alaska_banks_20261208`　|　上下界

## 求解方法

在每期按相同概率独立纳入产品。按原固定请求权重计算各产品的期望消耗。令每期座位状态的均值为初始容量扣除累计消耗，配额保证每个分量至少为 1。对相邻整数状态混合，从而可选择所有相应菜单。按此分布加总原 D1 行，各期常数及座位系数逐期抵消，给出最小化问题全域下界。原仿射可行参数给上界。

## 结果

下界约为 923859381.50803，上界约为 924022915.52225，相对界宽为 0.017698047%。端点以结果文件中的原始数值为准。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0450 real "bts_alaska_banks_20261208" --strict --solution "optimization_problem_sets/05_aviation_rail_maritime_ports/Choice-Aware-Airline-Network-Revenue-Management_TS_2009/solutions/real/bts_alaska_banks_20261208/bounds.json"
```

输入文件 SHA-256 为 `61f70010fc70ca9add299c301718b54c5fcfa49157f702fca9f42a1b6b2edc30`。
