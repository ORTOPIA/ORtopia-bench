# P0441　采购补贴

实例 `P0441-real-contract-network-v2`　|　逐项最优解

## 求解方法

对采购补贴的每个输入行分别核对经验分布和预算。验证该行合同的预期收益达到理论上限，按原行序输出。

## 结果

各分量保存在结果文件的 benchmark.value 中。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0441 real "P0441-real-contract-network-v2" --strict --solution "optimization_problem_sets/08_finance_business/Purchase-Subsidies-And-Retail-Pricing_POM(UTD-24)_2017/solutions/real/P0441-real-contract-network-v2/optimal_solution.json"
```

输入文件 SHA-256 为 `9fcbac4008d60f4e56f4ef21f006263512a3ce53c561d7f43d183f7426c1972f`。
