# P0060　依据给定情景评估进行资源配置

实例 `P0060-MARKVEND-TRIO-28837-199-5902-7120`　|　最优解

## 求解方法

用 Benders 分解分离资源配置和情景评估。逐个情景生成原变量空间的割，用有理数比较主问题的界与可行配置的总值。

## 结果

目标值为 -0.8693164915592013。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0060 real "P0060-MARKVEND-TRIO-28837-199-5902-7120" --strict --solution "optimization_problem_sets/12_general_optimization_network_modeling/Scenario-Based-Resource-Allocation_IJOC(UTD-24)_2024/solutions/real/P0060-MARKVEND-TRIO-28837-199-5902-7120/optimal_solution.json"
```

输入文件 SHA-256 为 `7857c8cbbe46af111a7c518cf6650e1df0166ee4323b01cc1ad8988933e27563`。
