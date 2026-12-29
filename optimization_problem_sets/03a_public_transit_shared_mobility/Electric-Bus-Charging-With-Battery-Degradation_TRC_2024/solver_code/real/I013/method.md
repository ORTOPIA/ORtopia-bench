# P0148　考虑充电与电池退化的电动公交班次接续

实例 `I013`　|　最优解

## 求解方法

按时间顺序穷举三辆同型车的全部合法链划分。逐链后推最低电量，再前推仅补足后续所需部分。将各 SOC 档的成本积分写成单调凸函数，充电积分总和等于全部放电积分加终点势减起点势。每次放电深度固定，最小可行电量逐段同时使放电和总补能成本最低。

## 结果

目标值为 1194.83937。

## 重新求解

在仓库根目录运行。默认读取所附决策作为初始方案，可用 --start 指定同一实例的其他初始方案。输出路径必须为新文件。

```sh
python "optimization_problem_sets/03a_public_transit_shared_mobility/Electric-Bus-Charging-With-Battery-Degradation_TRC_2024/solver_code/real/I013/optimize_real.py" "optimization_problem_sets/03a_public_transit_shared_mobility/Electric-Bus-Charging-With-Battery-Degradation_TRC_2024/data_instances/real/I013/instance.json" P0148-candidate.json
```

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0148 real "I013" --strict --solution "optimization_problem_sets/03a_public_transit_shared_mobility/Electric-Bus-Charging-With-Battery-Degradation_TRC_2024/solutions/real/I013/optimal_solution.json"
```

输入文件 SHA-256 为 `609ea1f63cca9949d61acc5538549a3688cea94758d52c994fb7267113d37a51`。
