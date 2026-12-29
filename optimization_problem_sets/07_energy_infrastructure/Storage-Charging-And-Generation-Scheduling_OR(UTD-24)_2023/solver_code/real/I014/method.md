# P0062　储能设备的充电与发电时段安排

实例 `I014`　|　最优解

## 求解方法

逐时段联合安排充电与发电，把期末电量递推到下一期，按实际电价计算净收入，核对功率和库存限制。采用同一输入的全局最优性记录。

本条复用输入完全一致的存档求解证据。当前检查重算已给方案的可行性和可核验的目标部分。

## 结果

目标值为 32446.290210236217。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0062 real "I014" --strict --solution "optimization_problem_sets/07_energy_infrastructure/Storage-Charging-And-Generation-Scheduling_OR(UTD-24)_2023/solutions/real/I014/optimal_solution.json"
```

输入文件 SHA-256 为 `35051310cb73dc030c506922699ab89f9304f93a982e53a93af4acab67fb1f61`。
