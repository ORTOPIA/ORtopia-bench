# P0542　任意切换下的安全初始配置

实例 `IV-09`　|　最优解

## 求解方法

对各切换模式核对初始配置的安全不等式，用边界端点计算可行区间，比较线性目标并以精确分数记录最优配置。

## 结果

目标值为 -0.1818394138533178。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0542 real "IV-09" --strict --solution "optimization_problem_sets/12_general_optimization_network_modeling/Robust-Initial-Configuration-Under-Switching_MOR_2025/solutions/real/IV-09/optimal_solution.json"
```

输入文件 SHA-256 为 `f06a40a38bf9b63e758f83f3554b0421714cbd303b8d10d9afaf76a9ba3a0b88`。
