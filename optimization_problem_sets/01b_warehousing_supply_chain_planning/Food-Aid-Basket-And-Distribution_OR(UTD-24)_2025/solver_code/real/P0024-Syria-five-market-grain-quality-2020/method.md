# P0024　兼顾营养与适口性的食品篮采购配送

实例 `P0024-Syria-five-market-grain-quality-2020`　|　最优解

## 求解方法

联立各食物的多源采购、所有弧容量与中转守恒、逐日营养与组别限额，保留完整100神经元的分段线性评分约束。

## 结果

目标值为 69548043.71504249。

## 重新求解

在仓库根目录运行。默认读取所附决策作为初始方案，可用 --start 指定同一实例的其他初始方案。输出路径必须为新文件。需要安装 gurobipy。使用 Gurobi 时需有相应许可。

```sh
python "optimization_problem_sets/01b_warehousing_supply_chain_planning/Food-Aid-Basket-And-Distribution_OR(UTD-24)_2025/solver_code/real/P0024-Syria-five-market-grain-quality-2020/optimize_real.py" "optimization_problem_sets/01b_warehousing_supply_chain_planning/Food-Aid-Basket-And-Distribution_OR(UTD-24)_2025/data_instances/real/P0024-Syria-five-market-grain-quality-2020/instance.json" P0024-candidate.json
```

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0024 real "P0024-Syria-five-market-grain-quality-2020" --strict --solution "optimization_problem_sets/01b_warehousing_supply_chain_planning/Food-Aid-Basket-And-Distribution_OR(UTD-24)_2025/solutions/real/P0024-Syria-five-market-grain-quality-2020/optimal_solution.json"
```

输入文件 SHA-256 为 `0ae92b66b0d733509e4435dfa8fb8aeb6a9f1203c5089a17db31f0d200d253d3`。
