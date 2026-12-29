# P0028　多式联运班次定价与货主服务选择

实例 `P0028-Guarulhos-Frequencies`　|　最优解

## 求解方法

逐单按保留价与竞品价的较小值消去成交价格。逐个空运班次线性化等待费用和订单量，所有市场同时受共享接驳容量与空舱费约束。

## 结果

目标值为 116683.0。

## 重新求解

在仓库根目录运行。默认读取所附决策作为初始方案，可用 --start 指定同一实例的其他初始方案。输出路径必须为新文件。需要安装 gurobipy。使用 Gurobi 时需有相应许可。

```sh
python "optimization_problem_sets/01a_freight_delivery/Competitive-Multimodal-Freight-Service-Pricing_TRE_2023/solver_code/real/P0028-Guarulhos-Frequencies/optimize_real.py" "optimization_problem_sets/01a_freight_delivery/Competitive-Multimodal-Freight-Service-Pricing_TRE_2023/data_instances/real/P0028-Guarulhos-Frequencies/instance.json" P0028-candidate.json
```

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0028 real "P0028-Guarulhos-Frequencies" --strict --solution "optimization_problem_sets/01a_freight_delivery/Competitive-Multimodal-Freight-Service-Pricing_TRE_2023/solutions/real/P0028-Guarulhos-Frequencies/optimal_solution.json"
```

输入文件 SHA-256 为 `42ba1623af90e2592b98b92f220fcca27c7fc16ced332db6276d3fce4313be0b`。
