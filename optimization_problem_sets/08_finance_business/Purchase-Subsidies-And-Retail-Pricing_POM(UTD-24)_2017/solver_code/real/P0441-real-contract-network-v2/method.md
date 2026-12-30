# P0441　采购补贴

实例 `P0441-real-contract-network-v2`　|　逐项最优解

## 求解方法

对采购补贴的每个输入行分别核对经验分布和预算。验证该行合同的预期收益达到理论上限，按原行序输出。

## 结果

共 10125 项，每项的结果顺序与实例输入一致。

答案文件为 `optimal_solution.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0441 real "P0441-real-contract-network-v2" --strict --solution "optimization_problem_sets/08_finance_business/Purchase-Subsidies-And-Retail-Pricing_POM(UTD-24)_2017/solutions/real/P0441-real-contract-network-v2/optimal_solution.json"
```

输入文件 SHA-256 为 `69c029ac7203ea1c4c0dd3cb230d9db2223c2375e1f2b3e32ce3aa313cbe5815`。
