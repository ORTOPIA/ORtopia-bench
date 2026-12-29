# P0007　有固定启用费用的不可拆分货物运输

实例 `P0007-REAL45-R3`　|　上下界

## 求解方法

同一批次同重同价件用整数件数建模，按卡车汇总共享容量，再展开为全部逐件分配。各车道载重不超过非负总载重。

## 结果

下界约为 673435，上界约为 673443，相对界宽为 0.0011879253%。端点以结果文件中的原始数值为准。

## 重新求解

在仓库根目录运行。默认读取所附决策作为初始方案，可用 --start 指定同一实例的其他初始方案。输出路径必须为新文件。需要安装 gurobipy。使用 Gurobi 时需有相应许可。

```sh
python "optimization_problem_sets/01a_freight_delivery/Capacitated-Fixed-Charge-Freight-Routing_IJOC(UTD-24)_2010/solver_code/real/P0007-REAL45-R3/optimize_real.py" "optimization_problem_sets/01a_freight_delivery/Capacitated-Fixed-Charge-Freight-Routing_IJOC(UTD-24)_2010/data_instances/real/P0007-REAL45-R3/instance.json" P0007-candidate.json
```

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0007 real "P0007-REAL45-R3" --strict --solution "optimization_problem_sets/01a_freight_delivery/Capacitated-Fixed-Charge-Freight-Routing_IJOC(UTD-24)_2010/solutions/real/P0007-REAL45-R3/bounds.json"
```

输入文件 SHA-256 为 `94e872f0c139588ce0fa626e495b0ccd3e6b9a478dd5c871c8fcafea563d894a`。
